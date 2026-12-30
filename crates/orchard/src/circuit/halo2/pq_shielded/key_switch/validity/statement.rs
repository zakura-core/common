//! The key switch validity ZKP.
//!
//! A key switch moves a wallet's notes to an address whose notes it can spend with a
//! post-quantum signature. The transaction carries one key switch authorization ZKP, which
//! the hardware wallet makes, and shows that it knows the spending key behind a commitment
//! `C`. For every [`KEY_SWITCH_INPUTS`] notes it also carries one of these, which the
//! wallet on the phone or computer makes from the viewing keys: an IronwoodJoinSplit that
//! spends notes under the keys in `C`, without the spending key. A software wallet makes
//! both.
//!
//! # Statement
//!
//! It is the IronwoodJoinSplit statement with [`KEY_SWITCH_INPUTS`] inputs and
//! [`KEY_SWITCH_OUTPUTS`] outputs, and one change. `ak`, `nk` and `rivk_ext` are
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
//! authorization proof too, and checks it and every validity proof of the transaction over
//! the same `C` and `SigHash`. The validator must check that `SigHash` covers `C`.

use crate::backend::halo2_proofs::{
    circuit::{Layouter, SimpleFloorPlanner, Value},
    plonk::{Circuit, Column, ConstraintSystem, Error, Instance as InstanceColumn},
};

use crate::backend::pasta_curves::pallas::Base as Fp;

use super::super::{
    super::ironwood_joinsplit::{
        Config, FIELD_BYTES, InputNote, KeyWords, OneTimeKey, OutputNote, join_split, key_bytes,
        viewing_keys,
    },
    hardware_wallet::{
        KEY_BYTES, KEY_COMMITMENT_EXTRA_BYTES, KEY_SWITCH_INPUTS, KEY_SWITCH_OUTPUTS,
        KeyCommitmentExtra, KeyCommitmentTrapdoor,
    },
    statement::key_commitment,
};
use crate::keys::FullViewingKey;

/// The key switch validity circuit, with its private inputs.
pub(super) struct KeySwitchValidity {
    /// The keys that every input is under, from [`key_bytes`].
    pub(super) keys: Value<[[u8; FIELD_BYTES]; 3]>,
    pub(super) extra: Value<[u8; KEY_COMMITMENT_EXTRA_BYTES]>,
    pub(super) trapdoor: Value<[u8; KEY_BYTES]>,
    /// The one-time key in the place of the internal one, if any.
    one_time: Value<OneTimeKey>,
    pub(super) inputs: [InputNote; KEY_SWITCH_INPUTS],
    pub(super) outputs: [OutputNote; KEY_SWITCH_OUTPUTS],
}

impl KeySwitchValidity {
    /// The witness for notes under `fvk`, whose keys open the commitment with `extra`
    /// under `trapdoor`.
    pub(super) fn new(
        fvk: &FullViewingKey,
        extra: &KeyCommitmentExtra,
        trapdoor: &KeyCommitmentTrapdoor,
        (inputs, outputs): (
            [InputNote; KEY_SWITCH_INPUTS],
            [OutputNote; KEY_SWITCH_OUTPUTS],
        ),
    ) -> Self {
        Self {
            keys: Value::known(key_bytes(fvk)),
            extra: Value::known(extra.to_bytes()),
            trapdoor: Value::known(trapdoor.to_bytes()),
            one_time: Value::known(None),
            inputs,
            outputs,
        }
    }

    /// This witness, with `one_time` in the place of the internal key.
    pub(super) fn with_one_time_key(mut self, one_time: OneTimeKey) -> Self {
        self.one_time = Value::known(one_time);
        self
    }

    /// The circuit without witnesses, which compiles to the same key.
    pub(super) fn unknown() -> Self {
        Self {
            keys: Value::unknown(),
            extra: Value::unknown(),
            trapdoor: Value::unknown(),
            one_time: Value::unknown(),
            inputs: core::array::from_fn(|_| InputNote::unknown()),
            outputs: core::array::from_fn(|_| OutputNote::unknown()),
        }
    }
}

/// The JoinSplit's configuration, and the public column of the words of `C`.
#[derive(Clone)]
pub(super) struct ValidityConfig {
    pub(super) join_split: Config<KEY_SWITCH_INPUTS, KEY_SWITCH_OUTPUTS>,
    commitment: Column<InstanceColumn>,
}

impl Circuit<Fp> for KeySwitchValidity {
    type Config = ValidityConfig;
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
        let (nk, ivks) = viewing_keys(
            &config,
            layouter.namespace(|| "viewing keys"),
            &keys,
            Some(self.one_time),
        )?;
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
