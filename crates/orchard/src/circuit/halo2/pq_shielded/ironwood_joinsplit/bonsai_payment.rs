//! The payment ZKP, which every wallet makes to spend notes at an address that commits to
//! its Bonsai key.
//!
//! # Statement
//!
//! It is the IronwoodJoinSplit statement with one change. The prover doesn't show an `sk`
//! that derives `ak`, `nk` and `rivk_ext`. Instead:
//!
//! - `ak` and `nk` are witnesses, and the circuit checks that each encodes an integer below
//!   `q_P`;
//! - `rivk_ext` is a hash of `ak`, `nk` and `qk`, where `qk` is a hash of a Bonsai public key
//!   `pk`, as in [`bonsai_viewing_key`](crate::hardware_wallet::bonsai_viewing_key);
//! - a Bonsai signature over `SigHash` and a range of input positions verifies under `pk`,
//!   and the range has every input of the statement.
//!
//! The address of each input commits to `rivk_ext`, `ak` and `nk` through its incoming
//! viewing key, and so to `pk`. Its public inputs are the JoinSplit's and the position of its
//! first input among the transaction's. The signature, its range and `pk` stay private, since
//! any of them could link a wallet's payments.
//!
//! The binary circuit hashes `pk`, and checks the signature and its range
//! ([`super::proof`]). This module binds `qk`, `SigHash`, the position and the result to
//! cells.

use crate::backend::ff::Field;
use crate::backend::halo2_gadgets::utilities::hinoki::reduction::le_words;
use crate::backend::halo2_proofs::{
    circuit::{Layouter, SimpleFloorPlanner, Value},
    plonk::{Circuit, ConstraintSystem, Error},
};

use super::{
    Config, FIELD_BYTES, FIELD_WORDS, Fp, InputNote, KEY_BYTES, KeyWords, OutputNote,
    SIGHASH_WORDS, join_split, key_bytes, keys::rivk_limbs, viewing_keys,
};
use crate::{hardware_wallet::QK_RIVK_DOMAIN, keys::FullViewingKey};

/// Region of the cells that the binary circuit binds: the words of `qk`, the public words
/// of `SigHash`, the public position of the first input, and a zero for whether the
/// signature or its range fails.
pub(super) const REGION: &str = "Bonsai signature check";
/// The number of cells of [`REGION`].
pub(super) const CELLS: usize = FIELD_WORDS + SIGHASH_WORDS + 2;
/// The row of the position of the first input, below the words of `SigHash` in their
/// column.
const FIRST_INPUT_ROW: usize = SIGHASH_WORDS;

/// The payment circuit with `N` inputs and `N` outputs, with its private inputs.
pub(super) struct BonsaiPayment<const N: usize> {
    pub(super) ak: Value<[u8; FIELD_BYTES]>,
    nk: Value<[u8; FIELD_BYTES]>,
    pub(super) qk: Value<[u8; KEY_BYTES]>,
    pub(super) inputs: [InputNote; N],
    outputs: [OutputNote; N],
}

impl<const N: usize> BonsaiPayment<N> {
    /// The witness for notes under `fvk`, whose `rivk_ext` derives from `qk`.
    pub(super) fn new(
        fvk: &FullViewingKey,
        qk: [u8; KEY_BYTES],
        (inputs, outputs): ([InputNote; N], [OutputNote; N]),
    ) -> Self {
        let [ak, nk, _] = key_bytes(fvk);
        Self {
            ak: Value::known(ak),
            nk: Value::known(nk),
            qk: Value::known(qk),
            inputs,
            outputs,
        }
    }

    /// The circuit without witnesses, which compiles to the same key.
    pub(super) fn unknown() -> Self {
        Self {
            ak: Value::unknown(),
            nk: Value::unknown(),
            qk: Value::unknown(),
            inputs: core::array::from_fn(|_| InputNote::unknown()),
            outputs: core::array::from_fn(|_| OutputNote::unknown()),
        }
    }
}

impl<const N: usize> Circuit<Fp> for BonsaiPayment<N> {
    type Config = Config<N>;
    type FloorPlanner = SimpleFloorPlanner;

    fn without_witnesses(&self) -> Self {
        Self::unknown()
    }

    fn configure(meta: &mut ConstraintSystem<Fp>) -> Self::Config {
        Config::configure::<true>(meta)
    }

    fn synthesize(&self, config: Config<N>, mut layouter: impl Layouter<Fp>) -> Result<(), Error> {
        let reduction = &config.reduction;
        config.input_hashes[0].load_table(&mut layouter)?;
        config.curve.load(&mut layouter)?;

        let ak = reduction.witness_words(&mut layouter, "ak", self.ak.map(le_words))?;
        let nk = reduction.witness_words(&mut layouter, "nk", self.nk.map(le_words))?;
        let qk = reduction.witness_words(&mut layouter, "qk", self.qk.map(le_words))?;
        let ak = reduction.require_canonical_words(layouter.namespace(|| "canonical ak"), ak)?;
        let nk = reduction.require_canonical_words(layouter.namespace(|| "canonical nk"), nk)?;

        layouter.assign_region(
            || REGION,
            |mut region| {
                for (row, word) in qk.iter().enumerate() {
                    word.copy_advice(|| "qk word", &mut region, config.membership, row)?;
                }
                for row in 0..=FIRST_INPUT_ROW {
                    region.assign_advice_from_instance(
                        || "SigHash word or first input",
                        config.sighash,
                        row,
                        config.membership,
                        FIELD_WORDS + row,
                    )?;
                }
                region.assign_advice_from_constant(
                    || "signature accepted",
                    config.membership,
                    CELLS - 1,
                    Fp::ZERO,
                )
            },
        )?;

        let rivk = rivk_limbs(
            // The lane that derives the keys from `sk` in the spending-key statement.
            &config.input_hashes[0],
            reduction,
            layouter.namespace(|| "rivk_ext"),
            QK_RIVK_DOMAIN,
            &qk,
            &ak,
            &nk,
        )?;
        let keys = KeyWords { ak, nk, rivk };
        let (nk, ivks) = viewing_keys(&config, layouter.namespace(|| "viewing keys"), &keys)?;
        join_split(
            &config,
            layouter.namespace(|| "JoinSplit"),
            &nk,
            &ivks,
            &self.inputs,
            &self.outputs,
        )
    }
}
