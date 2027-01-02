//! The payment ZKP, which every wallet makes to spend Ironwood notes.
//!
//! # Statement
//!
//! It is the IronwoodJoinSplit statement with a second way to authorize it. `ak` and `nk` are
//! witnesses, and the circuit checks that each encodes an integer below `q_P`. A private bit
//! chooses between two derivations:
//!
//! - From `sk`, which derives `ak`, `nk` and `rivk_ext`. Knowing it authorizes the payment.
//! - From a Bonsai public key `pk`. `rivk_ext` is a hash of `ak`, `nk` and `qk`, where `qk` is
//!   a hash of `pk`, as in
//!   [`bonsai_viewing_key`](crate::hardware_wallet::bonsai_viewing_key). A Bonsai signature
//!   over `SigHash` and a range of input positions verifies under `pk`, and the range has
//!   every input of the statement.
//!
//! The address of each input commits to `rivk_ext`, `ak` and `nk` through its incoming
//! viewing key. The two derivations hash different messages to `rivk_ext`, so an address can
//! be spent only by the one it was made with. The public inputs are the JoinSplit's and the
//! position of its first input among the transaction's. The choice, the signature, its range
//! and `pk` stay private, since any of them could link a wallet's payments.
//!
//! The circuit selects the external `rivk` preimage before hashing it. It
//! always derives `ask` and `nk` from the spending-key witness. The binary
//! circuit hashes `pk`, and checks the signature and its range
//! ([`super::proof`]). This module binds `qk`, `SigHash`, the position, the
//! choice and the result to cells.

use crate::backend::ff::Field;
use crate::backend::halo2_gadgets::utilities::hinoki::rigidity::Witness;
use crate::backend::halo2_gadgets::utilities::hinoki::{
    blake2b::{Blake2bHasher, FinalBlockSuffix},
    reduction::le_words,
};
use crate::backend::halo2_proofs::{
    circuit::{Layouter, SimpleFloorPlanner, Value},
    plonk::{Circuit, ConstraintSystem, Error},
};

use super::{
    Config, FIELD_BYTES, FIELD_WORDS, Fp, InputNote, KEY_BYTES, KeyWords, OutputNote,
    SIGHASH_WORDS, Scalar, join_split, key_bytes,
    keys::{spend_validating_key_x, spending_key_digests},
    prf_expand::{KEY_PREIMAGE_BYTES, LEGACY_RIVK_DOMAIN},
    viewing_keys,
};
use crate::{
    hardware_wallet::{OneTimeKeyId, QK_RIVK_DOMAIN},
    keys::FullViewingKey,
    note::PRF_EXPAND_PERSONALIZATION,
};

/// Region of the cells that the binary circuit binds: the words of `qk`, the public words
/// of `SigHash`, the public position of the first input, whether `sk` authorizes the payment,
/// and a zero for whether it needs a signature or a range that fails.
pub(super) const REGION: &str = "Bonsai signature check";
/// The number of cells of [`REGION`].
pub(super) const CELLS: usize = FIELD_WORDS + SIGHASH_WORDS + 3;
/// The row of the position of the first input, below the words of `SigHash` in their
/// column.
const FIRST_INPUT_ROW: usize = SIGHASH_WORDS;

/// A bit of the PRF domain separator that is set only for the Bonsai
/// preimage, whose suffix contains `ak` and `nk`.
const RIVK_SUFFIX_DOMAIN_BIT: u32 = (QK_RIVK_DOMAIN & !LEGACY_RIVK_DOMAIN).trailing_zeros();
const _: () = assert!(RIVK_SUFFIX_DOMAIN_BIT < u8::BITS);
/// Selects the external `rivk` byte count from the constrained domain.
pub(super) const RIVK_SUFFIX: FinalBlockSuffix = FinalBlockSuffix::new(
    KEY_PREIMAGE_BYTES,
    KEY_BYTES * u8::BITS as usize + RIVK_SUFFIX_DOMAIN_BIT as usize,
);

/// The payment circuit with `N` inputs and `N` outputs, with its private inputs.
pub(super) struct BonsaiPayment<const N: usize> {
    /// Whether the keys derive from `sk`, which then authorizes the payment.
    pub(super) by_sk: Value<bool>,
    sk: Value<[u8; KEY_BYTES]>,
    pub(super) ak: Value<[u8; FIELD_BYTES]>,
    nk: Value<[u8; FIELD_BYTES]>,
    pub(super) qk: Value<[u8; KEY_BYTES]>,
    /// The one-time key in the place of the internal one, if any.
    one_time: Value<Option<OneTimeKeyId>>,
    pub(super) inputs: [InputNote; N],
    outputs: [OutputNote; N],
}

impl<const N: usize> BonsaiPayment<N> {
    /// The witness for notes under `fvk`, which derives from `sk` if `by_sk` is set, and
    /// whose `rivk_ext` derives from `qk` otherwise.
    pub(super) fn new(
        fvk: &FullViewingKey,
        by_sk: bool,
        sk: [u8; KEY_BYTES],
        qk: [u8; KEY_BYTES],
        one_time: Option<OneTimeKeyId>,
        (inputs, outputs): ([InputNote; N], [OutputNote; N]),
    ) -> Self {
        let [ak, nk, _] = key_bytes(fvk);
        Self {
            by_sk: Value::known(by_sk),
            sk: Value::known(sk),
            ak: Value::known(ak),
            nk: Value::known(nk),
            qk: Value::known(qk),
            one_time: Value::known(one_time),
            inputs,
            outputs,
        }
    }

    /// The circuit without witnesses, which compiles to the same key.
    pub(super) fn unknown() -> Self {
        Self {
            by_sk: Value::unknown(),
            sk: Value::unknown(),
            ak: Value::unknown(),
            nk: Value::unknown(),
            qk: Value::unknown(),
            one_time: Value::unknown(),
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

        let by_sk = layouter.assign_region(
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
                    || "authorized",
                    config.membership,
                    CELLS - 1,
                    Fp::ZERO,
                )?;
                region.witness(
                    || "authorized by sk",
                    config.membership,
                    CELLS - 2,
                    || self.by_sk.map(|by_sk| Fp::from(u64::from(by_sk))),
                )
            },
        )?;

        let hash = &config.input_hashes[0];
        let from_sk =
            spending_key_digests(hash, &mut layouter.namespace(|| "keys from sk"), self.sk)?;
        let (bonsai_prefix, legacy_domain, suffix) = layouter.assign_region(
            || "external rivk inputs",
            |mut region| {
                let mut hasher = Blake2bHasher::new(hash, &mut region)?;
                let mut bonsai_prefix = hasher.encode_words(qk.iter())?;
                bonsai_prefix.extend(hasher.constant_byte(QK_RIVK_DOMAIN));
                let legacy_domain = hasher.constant_byte(LEGACY_RIVK_DOMAIN);
                let suffix = hasher.encode_words(ak.iter().chain(nk.iter()))?;
                Ok((bonsai_prefix, legacy_domain, suffix))
            },
        )?;
        let mut legacy_prefix = from_sk.key;
        legacy_prefix.extend(legacy_domain);
        let mut preimage = bonsai_prefix
            .iter()
            .zip(legacy_prefix.iter())
            .map(|(bonsai, legacy)| {
                config.payment.mux(
                    layouter.namespace(|| "select external rivk prefix nibble"),
                    &by_sk,
                    bonsai.cell(),
                    legacy.cell(),
                )
            })
            .collect::<Result<alloc::vec::Vec<_>, _>>()?;
        preimage.extend(suffix.iter().map(|nibble| nibble.cell().clone()));
        let digest = layouter.assign_region(
            || "external rivk PRF",
            |mut region| {
                Blake2bHasher::new(hash, &mut region)?.hash_with_suffix(
                    PRF_EXPAND_PERSONALIZATION,
                    &preimage,
                    RIVK_SUFFIX,
                )
            },
        )?;
        let ask = reduction.reduce::<Scalar>(layouter.namespace(|| "ask mod Fq"), &from_sk.ask)?;
        let nk_from_sk = reduction.reduce::<Fp>(layouter.namespace(|| "nk mod Fp"), &from_sk.nk)?;
        let rivk = reduction.reduce::<Scalar>(layouter.namespace(|| "rivk_ext mod Fq"), &digest)?;
        let ak_from_sk = spend_validating_key_x(&config.curve, reduction, &mut layouter, &ask)?;
        let nk_from_sk =
            reduction.base_from_words(layouter.namespace(|| "nk from sk"), &nk_from_sk)?;

        let keys = KeyWords { ak, nk, rivk };
        let ak = reduction.base_from_words(layouter.namespace(|| "ak"), &keys.ak)?;
        let (nk, ivks) = viewing_keys(
            &config,
            layouter.namespace(|| "viewing keys"),
            &keys,
            Some(self.one_time),
        )?;
        for (key, from_sk) in [(&ak, &ak_from_sk), (&nk, &nk_from_sk)] {
            let expected =
                (config.payment).mux(layouter.namespace(|| "key from sk"), &by_sk, key, from_sk)?;
            layouter.assign_region(
                || "key equals the one from sk",
                |mut region| region.constrain_equal(key.cell(), expected.cell()),
            )?;
        }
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
