//! The key switch validity ZKP.
//!
//! A key switch transaction carries two ZKPs. The hardware wallet makes the key switch
//! authorization ZKP, which shows that it knows the spending key behind a commitment
//! `C`. The wallet on the phone or computer, which holds only the viewing keys, makes
//! this one: an IronwoodJoinSplit that pays the transaction's fee from notes under the
//! same keys, without the spending key.
//!
//! # Statement
//!
//! It is the IronwoodJoinSplit statement with one change. `ak`, `nk` and `rivk_ext` are
//! witnesses, not derived from `sk`, and they open the public
//! `C = PRF^expand_r([D] || ak || nk || rivk_ext || extra)`, for a witnessed `r` and
//! `extra`. The circuit checks that `ak` and `nk` encode integers below `q_P`, and
//! `rivk_ext` one below `r_P`, so each key it uses has the one encoding that `C`
//! commits to.
//!
//! Its public inputs are the JoinSplit's, then `C` as eight little-endian 64-bit words
//! in a fourth instance column.
//!
//! # What a transaction validator must do
//!
//! This proof alone doesn't show that anyone knows `sk`, so on its own it must never
//! authorize a spend. `KeySwitchValidityKey::verify` therefore takes the key switch
//! authorization proof too, and checks both over the same `C` and `SigHash`.
//!
//! The validator must check that `SigHash` covers `C`. It must also append `C` to the
//! `KeySwitchTree`, so that later payments can show that the switch happened.

use crate::backend::halo2_proofs::{
    circuit::{Layouter, SimpleFloorPlanner, Value},
    plonk::{Circuit, Column, ConstraintSystem, Error, Instance as InstanceColumn},
};

use super::{
    Config, FIELD_BYTES, Fp, InputNote, KEY_BYTES, KeyWords, OutputNote, join_split, key_bytes,
    viewing_keys,
};
use crate::{
    hardware_wallet::{KEY_COMMITMENT_EXTRA_BYTES, KeyCommitmentExtra, KeyCommitmentTrapdoor},
    keys::FullViewingKey,
    recovery::key_switch::statement::key_commitment,
};

/// The key switch validity circuit with `N` inputs and `N` outputs, with its private
/// inputs.
pub(super) struct KeySwitchValidity<const N: usize> {
    /// The keys that every input is under, from [`key_bytes`].
    pub(super) keys: Value<[[u8; FIELD_BYTES]; 3]>,
    pub(super) extra: Value<[u8; KEY_COMMITMENT_EXTRA_BYTES]>,
    pub(super) trapdoor: Value<[u8; KEY_BYTES]>,
    pub(super) inputs: [InputNote; N],
    pub(super) outputs: [OutputNote; N],
}

impl<const N: usize> KeySwitchValidity<N> {
    /// The witness for notes under `fvk`, whose keys open the commitment with `extra`
    /// under `trapdoor`.
    pub(super) fn new(
        fvk: &FullViewingKey,
        extra: &KeyCommitmentExtra,
        trapdoor: &KeyCommitmentTrapdoor,
        (inputs, outputs): ([InputNote; N], [OutputNote; N]),
    ) -> Self {
        Self {
            keys: Value::known(key_bytes(fvk)),
            extra: Value::known(extra.to_bytes()),
            trapdoor: Value::known(trapdoor.to_bytes()),
            inputs,
            outputs,
        }
    }

    /// The circuit without witnesses, which compiles to the same key.
    pub(super) fn unknown() -> Self {
        Self {
            keys: Value::unknown(),
            extra: Value::unknown(),
            trapdoor: Value::unknown(),
            inputs: core::array::from_fn(|_| InputNote::unknown()),
            outputs: core::array::from_fn(|_| OutputNote::unknown()),
        }
    }
}

/// The JoinSplit's configuration, and the public column of the words of `C`.
#[derive(Clone)]
pub(super) struct ValidityConfig<const N: usize> {
    pub(super) join_split: Config<N>,
    commitment: Column<InstanceColumn>,
}

impl<const N: usize> Circuit<Fp> for KeySwitchValidity<N> {
    type Config = ValidityConfig<N>;
    type FloorPlanner = SimpleFloorPlanner;

    fn without_witnesses(&self) -> Self {
        Self::unknown()
    }

    fn configure(meta: &mut ConstraintSystem<Fp>) -> Self::Config {
        let join_split = Config::configure::<true>(meta);
        let commitment = meta.instance_column();
        meta.enable_equality(commitment);
        ValidityConfig {
            join_split,
            commitment,
        }
    }

    fn synthesize(
        &self,
        config: Self::Config,
        mut layouter: impl Layouter<Fp>,
    ) -> Result<(), Error> {
        let ValidityConfig {
            join_split: config,
            commitment,
        } = config;
        let reduction = &config.reduction;
        config.input_hashes[0].load_table(&mut layouter)?;
        config.curve.load(&mut layouter)?;

        let keys = KeyWords::witness(reduction, layouter.namespace(|| "keys"), self.keys)?;
        let (nk, ivks) = viewing_keys(&config, layouter.namespace(|| "viewing keys"), &keys)?;
        join_split(
            &config,
            layouter.namespace(|| "JoinSplit"),
            &nk,
            &ivks,
            &self.inputs,
            &self.outputs,
        )?;

        let words = key_commitment(
            // This lane hashes `ask` and `nk` in the form that derives them from `sk`.
            &config.input_hashes[0],
            &mut layouter,
            self.trapdoor,
            keys.words(),
            self.extra,
        )?;
        for (row, word) in words.iter().enumerate() {
            layouter.constrain_instance(word.cell(), commitment, row)?;
        }
        Ok(())
    }
}
