//! The statement with which a key switch spends the notes of the closed Orchard pool.
//!
//! Each input opens as in the spending key's [`orchard_recovery`] statement, whose module
//! says how the binding to the pool's tree works. Two things differ. A proof has
//! [`KEY_SWITCH_ORCHARD_INPUTS`] inputs, and the keys are those of the transaction's key
//! switch. As in its [validity] statement, `ak`, `nk` and `rivk_ext` are witnesses that open
//! the public `C`, so a wallet proves this without the spending key.
//!
//! The proof alone authorizes nothing: anyone with the viewing keys can make it.
//! [`KeySwitchValidityKey::verify`] checks it with the key switch authorization proof, over
//! the same `C` and `SigHash`. Software wallets use this statement too, so the chain doesn't
//! show which wallets keep their key on a device.
//!
//! [`KEY_SWITCH_ORCHARD_INPUTS`]: super::hardware_wallet::KEY_SWITCH_ORCHARD_INPUTS
//! [`orchard_recovery`]: super::super::orchard_recovery
//! [validity]: super::validity
//! [`KeySwitchValidityKey::verify`]: super::validity::KeySwitchValidityKey::verify

use alloc::vec::Vec;

use crate::backend::halo2_proofs::{
    circuit::{Layouter, SimpleFloorPlanner, Value},
    plonk::{Circuit, Column, ConstraintSystem, Error, Instance as InstanceColumn},
};
use crate::backend::pasta_curves::pallas::Base as Fp;
use crate::keys::FullViewingKey;
use crate::note::Nullifier;
use crate::value::ValueSum;

use super::{
    super::{
        ironwood_joinsplit::{
            FIELD_BYTES, KeyWords, SIGHASH_BYTES, instance_columns, key_bytes,
            tree::RecoveryAnchor, viewing_keys,
        },
        orchard_recovery::{Config as NotesConfig, InputNote},
    },
    hardware_wallet::{
        KEY_BYTES, KEY_COMMITMENT_EXTRA_BYTES, KEY_SWITCH_ORCHARD_INPUTS as NOTES, KeyCommitment,
        KeyCommitmentExtra, KeyCommitmentTrapdoor,
    },
    statement::{commitment_words, key_commitment},
};

mod proof;
#[cfg(all(test, feature = "recovery-circuit"))]
mod testing;
#[cfg(all(test, feature = "recovery-circuit"))]
mod tests;
mod witness;

pub use proof::KeySwitchOrchardKey;
pub use witness::{KeySwitchOrchardWitness, OrchardRecoveryPath, OrchardRecoveryTree};

/// The base-2 logarithm of the circuit's rows.
const ROW_LOG: u32 = 15;

/// Configuration of the circuit.
#[derive(Clone)]
struct Config {
    /// The keys take two BLAKE2b lanes, and nothing else needs one.
    notes: NotesConfig<0>,
    /// The words of `C`.
    commitment: Column<InstanceColumn>,
}

/// The circuit, with its private inputs.
struct KeySwitchOrchard {
    /// The keys that every input is under, from [`key_bytes`].
    keys: Value<[[u8; FIELD_BYTES]; 3]>,
    extra: Value<[u8; KEY_COMMITMENT_EXTRA_BYTES]>,
    trapdoor: Value<[u8; KEY_BYTES]>,
    inputs: [InputNote; NOTES],
}

impl KeySwitchOrchard {
    /// The witness for notes under `fvk`, whose keys open the commitment with `extra` under
    /// `trapdoor`.
    fn new(
        fvk: &FullViewingKey,
        extra: &KeyCommitmentExtra,
        trapdoor: &KeyCommitmentTrapdoor,
        inputs: [InputNote; NOTES],
    ) -> Self {
        Self {
            keys: Value::known(key_bytes(fvk)),
            extra: Value::known(extra.to_bytes()),
            trapdoor: Value::known(trapdoor.to_bytes()),
            inputs,
        }
    }

    /// The circuit without witnesses, which compiles to the same key.
    fn unknown() -> Self {
        Self {
            keys: Value::unknown(),
            extra: Value::unknown(),
            trapdoor: Value::unknown(),
            inputs: core::array::from_fn(|_| InputNote {
                note: Value::unknown(),
                epk: Value::unknown(),
                scope: Value::unknown(),
                path: None,
            }),
        }
    }
}

impl Circuit<Fp> for KeySwitchOrchard {
    type Config = Config;
    type FloorPlanner = SimpleFloorPlanner;

    fn without_witnesses(&self) -> Self {
        Self::unknown()
    }

    fn configure(meta: &mut ConstraintSystem<Fp>) -> Self::Config {
        let notes = NotesConfig::configure(meta);
        let commitment = meta.instance_column();
        meta.enable_equality(commitment);
        Config { notes, commitment }
    }

    fn synthesize(
        &self,
        config: Self::Config,
        mut layouter: impl Layouter<Fp>,
    ) -> Result<(), Error> {
        let shared = &config.notes.shared;
        shared.input_hashes[0].load_table(&mut layouter)?;
        shared.curve.load(&mut layouter)?;
        let keys = KeyWords::witness(&shared.reduction, layouter.namespace(|| "keys"), self.keys)?;
        let (nk, ivks) = viewing_keys(shared, layouter.namespace(|| "viewing keys"), &keys, None)?;
        config
            .notes
            .spend(layouter.namespace(|| "notes"), &self.inputs, &nk, &ivks)?;
        let words = key_commitment(
            &shared.input_hashes[0],
            &mut layouter,
            self.trapdoor,
            keys.words(),
            self.extra,
        )?;
        for (row, word) in words.iter().enumerate() {
            layouter.constrain_instance(word.cell(), config.commitment, row)?;
        }
        Ok(())
    }
}

/// Public inputs to the circuit, without the key commitment, which the transaction holds
/// once for every proof of its key switch.
#[derive(Clone, Debug)]
pub struct Instance {
    /// The anchor of the static tree of the Orchard pool.
    anchor: RecoveryAnchor,
    /// What each input reveals: its Orchard nullifier, if it has a value.
    pub(super) nullifiers: [Nullifier; NOTES],
    /// The transaction digest that the proof is made over.
    pub(super) sighash: [u8; SIGHASH_BYTES],
    /// The value leaving the Orchard pool, which is never negative.
    orchard_balance: ValueSum,
}

impl Instance {
    /// Constructs an [`Instance`] from its parts. `nullifiers` is what each input reveals,
    /// `sighash` the transaction digest that the proof is made over, and `value_balance`
    /// the value that leaves the Orchard pool.
    pub fn from_parts(
        anchor: RecoveryAnchor,
        nullifiers: [Nullifier; NOTES],
        sighash: [u8; SIGHASH_BYTES],
        value_balance: i64,
    ) -> Self {
        Self {
            anchor,
            nullifiers,
            sighash,
            orchard_balance: ValueSum::from_raw(value_balance),
        }
    }

    /// The instance columns: the limbs of the anchor and then what each input reveals, the
    /// transaction digest, the balance, and the words of `commitment`.
    pub(super) fn columns(&self, commitment: &KeyCommitment) -> Vec<Vec<Fp>> {
        let mut primary = self.anchor.limbs().to_vec();
        primary.extend(self.nullifiers.map(|nullifier| nullifier.inner()));
        let mut columns = instance_columns(primary, &self.sighash, &[self.orchard_balance]);
        columns.push(commitment_words(commitment));
        columns
    }
}
