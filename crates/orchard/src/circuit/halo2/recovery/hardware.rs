//! The hardware-wallet form of the IronwoodJoinSplit, for a demo of the key switch.
//!
//! A hardware wallet keeps `sk` on the device, so the phone cannot prove knowledge of
//! it. Once per wallet, the device publishes a key commitment
//! `C = PRF^expand_r(0xFE || ak || nk || rivk_ext || k)`, where `k` is the digest of a
//! Bonsai public key that it derives from its seed. The device proves that `C`
//! opens to the keys of its `sk` (the key switch authorization ZKP), and the phone
//! proves the rest. This module holds the two statements that the phone proves:
//!
//! - **Validity**, for the key switch transaction: an IronwoodJoinSplit that pays its
//!   fee and opens the public `C` with the keys that it spends under. The node then
//!   appends `H_reg(C)` to the key switch tree.
//! - **Payment**, for every later transaction: an IronwoodJoinSplit whose keys open a
//!   private `C`, with `k` the digest of a Bonsai key that signed the public
//!   `SigHash`, and `H_reg(C)` a leaf of the key switch tree at its public root. The
//!   verifier must take that root from the block of the JoinSplit's anchor.
//!
//! Both are the recovery statement with `sk` replaced by witnessed `ak`, `nk` and
//! `rivk_ext`. The field circuit binds the words of those keys, and the public
//! words that the binary gates need, into one column that requires binary bindings
//! ([`bind_cells`]). The binary gates are in `gates`.
//!
//! # Demo choices
//!
//! - The mode is two separate keys, not a public mode bit in one statement.
//! - The key switch tree is a second tree of the note tree's depth, with BLAKE3
//!   derive-key contexts of its own.
//! - The contexts, transcript domains and `PRF^expand` bytes are working values,
//!   named like the recovery tree's and not yet assigned by a ZIP.
//! - The Bonsai check follows the v2 profile of `zpq-blake2-160` ([`BONSAI_V2`],
//!   W375), from the unreleased bonsai branch that adds it.
//! - Nothing pins the compiled keys. Each process compiles them from this code.

use alloc::{string::String, vec, vec::Vec};

use crate::backend::ff::Field;
use crate::backend::group::Curve;
use crate::backend::halo2_gadgets::utilities::reduction::{CheckedWord, le_words};
use crate::backend::halo2_proofs::{
    circuit::{Layouter, SimpleFloorPlanner, Value},
    plonk::{
        Advice, Circuit, Column, ConstraintSystem, Error, Instance as InstanceColumn,
        hinoki::{BinaryCircuitBuilder, CellAddress, HinokiKey, HinokiProof, InstanceValue},
    },
};

use crate::hardware_wallet::{
    BONSAI_V2, BonsaiProfile, JOINSPLIT_SIZES, JoinSplitPublic, JoinSplitWitness,
    PaymentAuthorization, TreePath,
};
use crate::{
    hardware_wallet::{BONSAI_KEY_ID_PERSONALIZATION, COMMITMENT_DOMAIN},
    keys::{FullViewingKey, SpendingKey},
    note::{ExtractedNoteCommitment, Nullifier},
    value::ValueSum,
};

use super::{
    Cell, Config, FIELD_BYTES, FIELD_WORDS, Fp, InputNote, Instance, IronwoodJoinSplit, OutputNote,
    ROOT_LIMBS, SIGHASH_WORDS, Scalar, join_split,
    key_switch_authorization::{KeyCommitment, KeyCommitmentExtra, KeyCommitmentTrapdoor},
    prf_expand::INTERNAL_RIVK_DOMAIN,
    proof::{
        self, PROFILE, RECOVERY_HASH_WORD_BUDGETS, RecoveryKey,
        binary::{self, Recipe},
        distinct_nullifiers, instance_refs, instance_shape_with,
        layout::Layout,
        preimages::{self, known, note_calls, prf},
    },
    row_log,
    tree::{LegacyLeaf, RecoveryAnchor, RecoveryPath},
    viewing_keys,
};

mod bonsai;
mod gates;
#[cfg(test)]
mod tests;
mod tree;

pub use tree::{HardwareTree, TreeKind, note_leaf, note_leaf_of_bytes, registration_leaf};

/// `ak`, `nk` and `rivk_ext`, four 64-bit words each.
const KEY_WORDS: usize = 3 * FIELD_WORDS;
/// `C` is a BLAKE2b-512 digest, public as eight 64-bit words.
const COMMITMENT_WORDS: usize = 8;
/// The region of the cells that the binary gates bind.
const HARDWARE_REGION: &str = "hardware wallet bindings";
/// Separates the payment statement's transcripts.
const PAYMENT_DOMAIN: &[u8] = b"zcash/ironwood-hw-joinsplit-payment/native-pallas/v1";
/// Separates the validity statement's transcripts.
const VALIDITY_DOMAIN: &[u8] = b"zcash/ironwood-hw-joinsplit-validity/native-pallas/v1";
/// The error of a key asked for a size that is not one of [`JOINSPLIT_SIZES`].
const UNSUPPORTED_SIZE: &str = "no JoinSplit circuit of this size";
/// The error of a witness whose size differs from the key's.
const SIZE_MISMATCH: &str = "the witness and the key differ in size";

/// Evaluates `$body` with the constant `$n` set to `$notes`, so that `$body` can
/// name the circuit of that size, or `$unsupported` if no circuit has that size.
macro_rules! with_size {
    ($notes:expr, $unsupported:expr, |$n:ident| $body:expr) => {
        match $notes {
            notes if notes == JOINSPLIT_SIZES[0] => {
                const $n: usize = JOINSPLIT_SIZES[0];
                $body
            }
            notes if notes == JOINSPLIT_SIZES[1] => {
                const $n: usize = JOINSPLIT_SIZES[1];
                $body
            }
            _ => $unsupported,
        }
    };
}
// `with_size!` has an arm for each size.
const _: () = assert!(JOINSPLIT_SIZES.len() == 2);

impl JoinSplitPublic {
    /// The public columns of a JoinSplit of `notes` inputs and outputs, then the
    /// column `extra` that a hardware-wallet statement adds, or `None` if it has
    /// another size, or a nullifier or commitment does not encode a field element.
    fn instances(
        &self,
        notes: usize,
        sighash: &[u8; 32],
        extra: Option<Vec<Fp>>,
    ) -> Option<Vec<Vec<Fp>>> {
        if self.nullifiers.len() != notes || self.commitments.len() != notes {
            return None;
        }
        let nullifiers = self
            .nullifiers
            .iter()
            .map(|bytes| Option::from(Nullifier::from_bytes(bytes)))
            .collect::<Option<_>>()?;
        let commitments = self
            .commitments
            .iter()
            .map(|bytes| Option::from(ExtractedNoteCommitment::from_bytes(bytes)))
            .collect::<Option<_>>()?;
        let mut columns = Instance {
            anchor: RecoveryAnchor { root: self.anchor },
            nullifiers,
            commitments,
            sighash: *sighash,
            value_balance: ValueSum::from_raw(self.value_balance),
        }
        .to_halo2_instance();
        columns.extend(extra);
        Some(columns)
    }
}

/// The public words of `C`, which the validity statement adds.
fn commitment_column(commitment: &KeyCommitment) -> Vec<Fp> {
    let bytes = commitment.to_bytes();
    let words = bytes.as_chunks::<8>().0.iter();
    words
        .map(|word| Fp::from(u64::from_le_bytes(*word)))
        .collect()
}

/// The public limbs of the key switch tree's root, which the payment statement adds.
fn key_switch_root_column(root: [u8; 32]) -> Vec<Fp> {
    RecoveryAnchor { root }.limbs().to_vec()
}

impl JoinSplitWitness {
    /// The circuit with this witness, or an error unless it has `N` inputs.
    fn circuit<const N: usize, const PAYMENT: bool>(
        &self,
    ) -> Result<HardwareJoinSplit<N, PAYMENT>, String> {
        let keys = self.fvk.to_bytes();
        let keys = keys.as_chunks::<FIELD_BYTES>().0;
        let (inputs, outputs) = self.circuit_notes()?;
        Ok(HardwareJoinSplit {
            keys: Value::known([keys[0], keys[1], keys[2]]),
            inputs,
            outputs,
        })
    }

    /// The private inputs of every note, as both forms of the circuit take them,
    /// or an error unless the witness has `N` inputs.
    fn circuit_notes<const N: usize>(&self) -> Result<([InputNote; N], [OutputNote; N]), String> {
        let inputs = self.inputs.iter().map(|(note, path)| InputNote {
            note: Value::known(*note),
            g_d: Value::known(note.recipient().g_d().to_affine()),
            path: Some(RecoveryPath {
                leaf: LegacyLeaf::from(note).encoded(),
                siblings: path.siblings,
                position: path.position,
            }),
            scope: Value::known(
                self.fvk
                    .scope_for_address(&note.recipient())
                    .expect("checked in new"),
            ),
        });
        let outputs = self.outputs.iter().map(|note| OutputNote {
            g_d: Value::known(note.recipient().g_d().to_affine()),
            pk_d: Value::known(note.recipient().pk_d().inner().to_affine()),
            value: Value::known(note.value()),
            rho: Value::known(note.rho()),
            rseed: Value::known(*note.rseed()),
        });
        Ok((
            inputs
                .collect::<Vec<_>>()
                .try_into()
                .map_err(|_| SIZE_MISMATCH)?,
            outputs
                .collect::<Vec<_>>()
                .try_into()
                .map_err(|_| SIZE_MISMATCH)?,
        ))
    }
}

/// The compiled validity statement, for the key switch transaction.
#[derive(Debug)]
pub struct ValidityKey(CompiledKey);

impl ValidityKey {
    /// Compiles the statement for a JoinSplit of `notes` inputs and outputs, one
    /// of [`JOINSPLIT_SIZES`].
    pub fn new(notes: usize) -> Result<Self, String> {
        with_size!(notes, Err(UNSUPPORTED_SIZE.into()), |N| {
            CompiledKey::new::<N, false>().map(Self)
        })
    }

    /// The number of inputs, and of outputs, of the JoinSplits that the key proves.
    pub fn notes(&self) -> usize {
        self.0.notes
    }

    /// Proves the JoinSplit of `witness` over `sighash`, opening
    /// `C = KeyCommitment::derive(fvk, extra, trapdoor)`. Fails unless the
    /// witness has the key's size.
    pub fn prove(
        &self,
        witness: &JoinSplitWitness,
        trapdoor: &KeyCommitmentTrapdoor,
        extra: &KeyCommitmentExtra,
        sighash: &[u8; 32],
    ) -> Result<Vec<u8>, String> {
        let commitment = KeyCommitment::derive(&witness.fvk, extra, trapdoor);
        let instances = witness
            .public()?
            .instances(self.notes(), sighash, Some(commitment_column(&commitment)))
            .ok_or("invalid public inputs")?;
        let keys = witness.fvk.to_bytes();
        let gates = gates::Witness {
            keys: &keys,
            trapdoor: &trapdoor.to_bytes(),
            mode: gates::WitnessMode::Validity {
                extra: &extra.to_bytes(),
            },
        };
        with_size!(self.notes(), Err(UNSUPPORTED_SIZE.into()), |N| {
            self.0
                .prove(&witness.circuit::<N, false>()?, &instances, &gates)
        })
    }

    /// Returns whether `proof` proves a JoinSplit with these public inputs whose keys
    /// open `commitment`. Public inputs of another size are rejected.
    pub fn verify(
        &self,
        public: &JoinSplitPublic,
        commitment: &KeyCommitment,
        sighash: &[u8; 32],
        proof: &[u8],
    ) -> bool {
        public
            .instances(self.notes(), sighash, Some(commitment_column(commitment)))
            .is_some_and(|instances| self.0.verify(&instances, proof))
    }

    /// The digest of the compiled key.
    pub fn key_digest(&self) -> [u8; 32] {
        self.0.key.key_digest()
    }
}

/// The compiled payment statement.
#[derive(Debug)]
pub struct PaymentKey {
    key: CompiledKey,
    profile: BonsaiProfile,
}

impl PaymentKey {
    /// Compiles the statement for `profile` and a JoinSplit of `notes` inputs and
    /// outputs, one of [`JOINSPLIT_SIZES`].
    pub fn new(profile: BonsaiProfile, notes: usize) -> Result<Self, String> {
        if profile != BONSAI_V2 {
            return Err(alloc::format!(
                "no gates for the Bonsai profile {}",
                profile.name
            ));
        }
        with_size!(notes, Err(UNSUPPORTED_SIZE.into()), |N| {
            CompiledKey::new::<N, true>().map(|key| Self { key, profile })
        })
    }

    /// The number of inputs, and of outputs, of the JoinSplits that the key proves.
    pub fn notes(&self) -> usize {
        self.key.notes
    }

    /// Proves the JoinSplit of `witness` over `sighash`, with `authorization` from the
    /// device whose key commitment, under `trapdoor`, has its leaf at `registration`
    /// in the key switch tree with the root `key_switch_root`. Fails unless the
    /// witness has the key's size.
    pub fn prove(
        &self,
        witness: &JoinSplitWitness,
        trapdoor: &KeyCommitmentTrapdoor,
        key_switch_root: [u8; 32],
        registration: &TreePath,
        sighash: &[u8; 32],
        authorization: &PaymentAuthorization,
    ) -> Result<Vec<u8>, String> {
        let extra = key_switch_root_column(key_switch_root);
        let instances = witness
            .public()?
            .instances(self.notes(), sighash, Some(extra))
            .ok_or("invalid public inputs")?;
        let keys = witness.fvk.to_bytes();
        let gates = gates::Witness {
            keys: &keys,
            trapdoor: &trapdoor.to_bytes(),
            mode: gates::WitnessMode::Payment {
                public_key: &authorization.public_key,
                registration,
                sighash,
                signature: &authorization.signature,
            },
        };
        with_size!(self.notes(), Err(UNSUPPORTED_SIZE.into()), |N| {
            self.key
                .prove(&witness.circuit::<N, true>()?, &instances, &gates)
        })
    }

    /// Returns whether `proof` proves a JoinSplit with these public inputs, signed
    /// over `sighash` by a Bonsai key in the key switch tree with the root
    /// `key_switch_root`. The caller must take that root from the block of the
    /// JoinSplit's anchor. Public inputs of another size are rejected.
    pub fn verify(
        &self,
        public: &JoinSplitPublic,
        key_switch_root: [u8; 32],
        sighash: &[u8; 32],
        proof: &[u8],
    ) -> bool {
        let extra = key_switch_root_column(key_switch_root);
        public
            .instances(self.notes(), sighash, Some(extra))
            .is_some_and(|instances| self.key.verify(&instances, proof))
    }

    /// The Bonsai profile that the statement checks.
    pub fn profile(&self) -> BonsaiProfile {
        self.profile
    }

    /// The digest of the compiled key.
    pub fn key_digest(&self) -> [u8; 32] {
        self.key.key.key_digest()
    }
}

/// The compiled spending-key form of the JoinSplit, which a software wallet proves:
/// the circuit derives every key from `sk`. Its two-note form is the pinned
/// Recovery key.
#[derive(Debug)]
pub struct SoftwareKey(RecoveryKey);

impl SoftwareKey {
    /// Compiles the statement for a JoinSplit of `notes` inputs and outputs, one of
    /// [`JOINSPLIT_SIZES`]. Fails if the two-note key differs from the pinned digest.
    pub fn new(notes: usize) -> Result<Self, String> {
        with_size!(notes, Err(UNSUPPORTED_SIZE.into()), |N| {
            let empty = IronwoodJoinSplit::<N, true> {
                sk: Value::unknown(),
                inputs: core::array::from_fn(|_| InputNote {
                    note: Value::unknown(),
                    g_d: Value::unknown(),
                    path: None,
                    scope: Value::unknown(),
                }),
                outputs: core::array::from_fn(|_| OutputNote {
                    g_d: Value::unknown(),
                    pk_d: Value::unknown(),
                    value: Value::unknown(),
                    rho: Value::unknown(),
                    rseed: Value::unknown(),
                }),
            };
            RecoveryKey::from_circuit(&empty).map(Self)
        })
    }

    /// The number of inputs, and of outputs, of the JoinSplits that the key proves.
    pub fn notes(&self) -> usize {
        self.0.notes()
    }

    /// Proves the JoinSplit of `witness`, whose viewing key must be the one of `sk`,
    /// over `sighash`. Fails unless the witness has the key's size.
    pub fn prove(
        &self,
        sk: &SpendingKey,
        witness: &JoinSplitWitness,
        sighash: &[u8; 32],
    ) -> Result<Vec<u8>, String> {
        if FullViewingKey::from(sk) != witness.fvk {
            return Err("the notes are not under this spending key".into());
        }
        let instances = witness
            .public()?
            .instances(self.notes(), sighash, None)
            .ok_or("invalid public inputs")?;
        with_size!(self.notes(), Err(UNSUPPORTED_SIZE.into()), |N| {
            let (inputs, outputs) = witness.circuit_notes::<N>()?;
            let circuit = IronwoodJoinSplit::<N, true> {
                sk: Value::known(*sk),
                inputs,
                outputs,
            };
            let paths = proof::paths(&circuit)?;
            self.0
                .prove_with_paths(&circuit, &instance_refs(&instances), &paths)
                .map(|proof| proof.to_bytes())
        })
    }

    /// Returns whether `proof` proves a JoinSplit with these public inputs over
    /// `sighash`. Public inputs of another size are rejected.
    pub fn verify(&self, public: &JoinSplitPublic, sighash: &[u8; 32], proof: &[u8]) -> bool {
        public
            .instances(self.notes(), sighash, None)
            .is_some_and(|instances| {
                self.0
                    .decode_proof(&instances, proof)
                    .is_some_and(|proof| self.0.verify_instances(&instances, &proof))
            })
    }

    /// The digest of the compiled key.
    pub fn key_digest(&self) -> [u8; 32] {
        self.0.key_digest()
    }
}

/// A compiled statement of either mode.
#[derive(Debug)]
struct CompiledKey {
    key: HinokiKey,
    recipe: Recipe,
    /// The number of inputs, and of outputs.
    notes: usize,
}

impl CompiledKey {
    /// Compile the statement of the mode `PAYMENT` with `N` inputs and outputs.
    fn new<const N: usize, const PAYMENT: bool>() -> Result<Self, String> {
        let circuit = HardwareJoinSplit::<N, PAYMENT>::empty();
        let config = HardwareJoinSplit::<N, PAYMENT>::configure(&mut ConstraintSystem::default());
        let lengths = &preimages::lengths(N)[preimages::SPENDING_KEY_CALLS..];
        let (layout, cells) = Layout::discover(
            &circuit,
            &config.base,
            Some(lengths),
            Some((HARDWARE_REGION, config.bindings)),
        )?;
        let bindings = split_cells::<PAYMENT>(cells)?;
        let (binary, recipe) = binary::compile_with(
            BinaryCircuitBuilder::new().with_constant_folding(),
            layout.leaves,
            layout.roots,
            &layout.hashes,
            RECOVERY_HASH_WORD_BUDGETS,
            |circuit| gates::add(circuit, &bindings),
        )?;
        let extra = if PAYMENT {
            vec![InstanceValue::Unsigned(u128::BITS as u8); ROOT_LIMBS]
        } else {
            vec![InstanceValue::Unsigned(u64::BITS as u8); COMMITMENT_WORDS]
        };
        let key = HinokiKey::from_circuit_with_separated_binary(
            row_log(N),
            &circuit,
            if PAYMENT {
                PAYMENT_DOMAIN
            } else {
                VALIDITY_DOMAIN
            },
            Some(instance_shape_with(N, vec![extra])),
            binary,
            PROFILE,
        )?;
        Ok(Self {
            key,
            recipe,
            notes: N,
        })
    }

    /// Prove `circuit` with its hash preimages and paths, and the gates' inputs.
    fn prove<const N: usize, const PAYMENT: bool>(
        &self,
        circuit: &HardwareJoinSplit<N, PAYMENT>,
        instances: &[Vec<Fp>],
        gates: &gates::Witness<'_>,
    ) -> Result<Vec<u8>, String> {
        let instances = instance_refs(instances);
        if !self.accepts(&instances) {
            return Err("invalid public inputs".into());
        }
        let paths = circuit
            .inputs
            .each_ref()
            .map(|input| input.path.clone().expect("a witness has every path"));
        let inputs = self.recipe.witness_inputs_with(
            &paths,
            &circuit.preimages()?,
            &gates::witness(gates)?,
        )?;
        self.key
            .prove_circuit_with_binary(circuit, &instances, &inputs)
            .map(|proof| proof.to_bytes())
    }

    /// Decode `proof` and verify it against `instances`.
    fn verify(&self, instances: &[Vec<Fp>], proof: &[u8]) -> bool {
        let instances = instance_refs(instances);
        self.accepts(&instances)
            && HinokiProof::from_bytes(&self.key, proof)
                .is_some_and(|proof| self.key.verify(&instances, &proof))
    }

    /// Check the shape of the public columns, and that the nullifiers differ, which
    /// the recovery statement leaves to its verifier.
    fn accepts(&self, instances: &[&[Fp]]) -> bool {
        distinct_nullifiers(instances, self.notes) && self.key.accepts_instance(instances)
    }
}

/// Split the cells of [`HARDWARE_REGION`] in the order that [`bind_cells`] assigns
/// them.
fn split_cells<const PAYMENT: bool>(
    cells: Vec<CellAddress>,
) -> Result<gates::Bindings, &'static str> {
    let expected = KEY_WORDS
        + if PAYMENT {
            ROOT_LIMBS + SIGHASH_WORDS + 1
        } else {
            COMMITMENT_WORDS
        };
    if cells.len() != expected {
        return Err("unexpected hardware binding cells");
    }
    let (keys, rest) = cells.split_at(KEY_WORDS);
    let mode = if PAYMENT {
        let (key_switches, rest) = rest.split_at(ROOT_LIMBS);
        let (sighash, accepted) = rest.split_at(SIGHASH_WORDS);
        gates::Mode::Payment {
            key_switches: key_switches.to_vec(),
            sighash: sighash.to_vec(),
            accepted: accepted[0],
        }
    } else {
        gates::Mode::Validity {
            commitment: rest.to_vec(),
        }
    };
    Ok(gates::Bindings {
        keys: keys.to_vec(),
        mode,
    })
}

/// The hardware-wallet JoinSplit with `N` inputs and `N` outputs, with its private
/// inputs.
struct HardwareJoinSplit<const N: usize, const PAYMENT: bool> {
    /// `ak`, `nk` and `rivk_ext`, as [`FullViewingKey::to_bytes`] encodes them.
    keys: Value<[[u8; FIELD_BYTES]; 3]>,
    inputs: [InputNote; N],
    outputs: [OutputNote; N],
}

impl<const N: usize, const PAYMENT: bool> HardwareJoinSplit<N, PAYMENT> {
    /// The circuit without witnesses, for compiling keys.
    fn empty() -> Self {
        Self {
            keys: Value::unknown(),
            inputs: core::array::from_fn(|_| InputNote {
                note: Value::unknown(),
                g_d: Value::unknown(),
                path: None,
                scope: Value::unknown(),
            }),
            outputs: core::array::from_fn(|_| OutputNote {
                g_d: Value::unknown(),
                pk_d: Value::unknown(),
                value: Value::unknown(),
                rho: Value::unknown(),
                rseed: Value::unknown(),
            }),
        }
    }

    /// The preimages of the delegated BLAKE2b calls, in synthesis order: the
    /// internal `rivk`, then the recovery statement's calls for each note.
    fn preimages(&self) -> Result<Vec<Vec<u8>>, &'static str> {
        let [ak, nk, rivk] = known(self.keys)?;
        let mut preimages = Vec::with_capacity(1 + 4 * N);
        preimages.push(prf(&rivk, INTERNAL_RIVK_DOMAIN, &[&ak, &nk]));
        preimages.extend(note_calls(&self.inputs, &self.outputs)?);
        Ok(preimages)
    }
}

/// The recovery configuration, and the cells for the binary gates.
#[derive(Clone)]
struct HardwareConfig<const N: usize> {
    base: Config<N>,
    /// Every cell of this column is bound to the binary gates.
    bindings: Column<Advice>,
    /// The words of `C` in the validity mode, and the limbs of the key switch
    /// tree's root in the payment mode.
    extra: Column<InstanceColumn>,
}

impl<const N: usize, const PAYMENT: bool> Circuit<Fp> for HardwareJoinSplit<N, PAYMENT> {
    type Config = HardwareConfig<N>;
    type FloorPlanner = SimpleFloorPlanner;

    fn without_witnesses(&self) -> Self {
        Self::empty()
    }

    fn configure(meta: &mut ConstraintSystem<Fp>) -> Self::Config {
        let base = Config::configure::<true>(meta);
        let extra = meta.instance_column();
        meta.enable_equality(extra);
        let bindings = meta.advice_column();
        meta.enable_equality(bindings);
        meta.require_binary_binding(bindings);
        HardwareConfig {
            base,
            bindings,
            extra,
        }
    }

    fn synthesize(
        &self,
        config: Self::Config,
        mut layouter: impl Layouter<Fp>,
    ) -> Result<(), Error> {
        let base = &config.base;
        base.input_hashes[0].load_table(&mut layouter)?;
        base.curve.load(&mut layouter)?;
        let (nk, ivks, keys) =
            witness_keys(base, layouter.namespace(|| "hardware keys"), self.keys)?;
        join_split(
            base,
            layouter.namespace(|| "join-split"),
            &nk,
            &ivks,
            &self.inputs,
            &self.outputs,
        )?;
        bind_cells::<N, PAYMENT>(&config, layouter.namespace(|| "hardware bindings"), &keys)
    }
}

/// Witness `ak`, `nk` and `rivk_ext` as canonical words, and derive `nk` and the
/// incoming viewing keys from them. Returns those and the twelve key words.
fn witness_keys<const N: usize>(
    config: &Config<N>,
    mut layouter: impl Layouter<Fp>,
    keys: Value<[[u8; FIELD_BYTES]; 3]>,
) -> Result<(Cell, [Cell; 2], Vec<CheckedWord>), Error> {
    let reduction = &config.reduction;
    let [ak, nk, rivk] = keys.transpose_array();
    let ak = reduction.witness_words(&mut layouter, "hardware ak", ak.map(le_words))?;
    let ak = reduction.require_base_words(layouter.namespace(|| "canonical ak"), &ak)?;
    let nk = reduction.witness_words(&mut layouter, "hardware nk", nk.map(le_words))?;
    let nk = reduction.require_base_words(layouter.namespace(|| "canonical nk"), &nk)?;
    // `rivk_ext` is a scalar, which can exceed the base modulus. Reducing it as a
    // 512-bit integer gives its canonical scalar words.
    let rivk = rivk.map(|rivk| {
        let mut wide = [0; 2 * FIELD_WORDS];
        wide[..FIELD_WORDS].copy_from_slice(&le_words(rivk));
        wide
    });
    let rivk = reduction.witness_words(&mut layouter, "hardware rivk", rivk)?;
    let rivk = reduction.reduce::<Scalar>(layouter.namespace(|| "canonical rivk"), &rivk)?;
    let words = ak
        .iter()
        .chain(nk.iter())
        .chain(rivk.iter())
        .cloned()
        .collect();
    let (nk, ivks) = viewing_keys(config, layouter, &ak, &nk, &rivk)?;
    Ok((nk, ivks, words))
}

/// Assign the cells that the binary gates bind: the key words, then in the
/// validity mode the words of `C`, and in the payment mode the limbs of the key
/// switch tree's root, the `SigHash` words and a constant zero for the signature
/// check.
fn bind_cells<const N: usize, const PAYMENT: bool>(
    config: &HardwareConfig<N>,
    mut layouter: impl Layouter<Fp>,
    keys: &[CheckedWord],
) -> Result<(), Error> {
    let HardwareConfig {
        base,
        bindings,
        extra,
    } = config;
    layouter.assign_region(
        || HARDWARE_REGION,
        |mut region| {
            let mut row = 0..;
            let mut next = || row.next().expect("unbounded");
            for word in keys {
                word.copy_advice(|| "key word", &mut region, *bindings, next())?;
            }
            let extra_cells = if PAYMENT {
                ROOT_LIMBS
            } else {
                COMMITMENT_WORDS
            };
            for cell in 0..extra_cells {
                region.assign_advice_from_instance(
                    || "C word or key switch root limb",
                    *extra,
                    cell,
                    *bindings,
                    next(),
                )?;
            }
            if PAYMENT {
                for word in 0..SIGHASH_WORDS {
                    region.assign_advice_from_instance(
                        || "SigHash word",
                        base.sighash,
                        word,
                        *bindings,
                        next(),
                    )?;
                }
                region.assign_advice_from_constant(
                    || "signature accepted",
                    *bindings,
                    next(),
                    Fp::ZERO,
                )?;
            }
            Ok(())
        },
    )
}
