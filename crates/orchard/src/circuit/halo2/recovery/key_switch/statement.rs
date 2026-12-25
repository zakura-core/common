//! The key switch authorization circuit described in `authorization.md`, which a phone
//! proves with `KeySwitchAuthKey` and a hardware wallet with `hardware_wallet::device`.

use alloc::{vec, vec::Vec};

use crate::backend::ff::PrimeField;
use crate::backend::halo2_gadgets::{
    ecc::chip::CompleteCurveConfig,
    utilities::hinoki::{
        blake2b::{Blake2bConfig, Blake2bHasher, DIGEST_WORDS, message_bits},
        reduction::{CheckedWord, ReductionConfig},
    },
};
use crate::backend::halo2_proofs::{
    circuit::{AssignedCell, Layouter, SimpleFloorPlanner, Value},
    plonk::{Circuit, Column, ConstraintSystem, Error, Instance as InstanceColumn},
};
use crate::backend::pasta_curves::pallas::Base as Fp;

use super::super::gadget::{
    keys::{legacy_key_limbs, spend_validating_key_x},
    prf_expand::{ASK_DOMAIN, LEGACY_RIVK_DOMAIN, NK_DOMAIN, prf_expand},
};
use super::hardware_wallet::{
    COMMITMENT_DOMAIN, KEY_BYTES, KEY_COMMITMENT_EXTRA_BYTES, KeyCommitment, KeyCommitmentExtra,
    KeyCommitmentTrapdoor, commitment_preimage,
};
use crate::{
    keys::{FullViewingKey, SpendingKey},
    note::PRF_EXPAND_PERSONALIZATION,
};

type Cell = AssignedCell<Fp, Fp>;

/// Separates this statement's Hinoki transcripts from the JoinSplit's. It keeps the
/// statement's earlier name until it is assigned, since it feeds the key digest.
pub(crate) const TRANSCRIPT_DOMAIN: &[u8] = b"zcash/ironwood-key-binding/native-pallas/v1";
/// Pins everything verification takes from the key: the transcript domain, the
/// compiled relation with its binary bindings, the witness grid and the opening
/// profile.
pub(crate) const KEY_DIGEST: &[u8] = include_bytes!(
    "../../../../circuit_data/circuit_description_ironwood_key_switch_authorization"
);

/// The byte length of the message that a key switch authorization proof signs.
pub(crate) const KEY_SWITCH_AUTH_MESSAGE_BYTES: usize = 32;
pub(crate) const COMMITMENT_WORD_BYTES: usize = size_of::<u64>();
pub(crate) const MESSAGE_WORD_BYTES: usize = size_of::<u128>();
pub(crate) const MESSAGE_WORDS: usize = KEY_SWITCH_AUTH_MESSAGE_BYTES / MESSAGE_WORD_BYTES;

// The public inputs, by instance column. `configure` creates them in this order.
pub(crate) const COMMITMENT_COLUMN: usize = 0;
pub(crate) const MESSAGE_COLUMN: usize = 1;
pub(crate) const INSTANCE_COLUMNS: usize = 2;

/// The witness of the key switch authorization statement.
pub(crate) struct KeySwitchAuth {
    sk: Value<[u8; KEY_BYTES]>,
    extra: Value<[u8; KEY_COMMITMENT_EXTRA_BYTES]>,
    trapdoor: Value<[u8; KEY_BYTES]>,
}

impl KeySwitchAuth {
    /// The witness for `sk`'s keys and `extra` under `trapdoor`.
    pub(crate) fn new(
        sk: &SpendingKey,
        extra: &KeyCommitmentExtra,
        trapdoor: &KeyCommitmentTrapdoor,
    ) -> Self {
        Self {
            sk: Value::known(*sk.to_bytes()),
            extra: Value::known(extra.to_bytes()),
            trapdoor: Value::known(trapdoor.to_bytes()),
        }
    }

    /// The witness with no values, for key generation and verification.
    pub(crate) fn unknown() -> Self {
        Self {
            sk: Value::unknown(),
            extra: Value::unknown(),
            trapdoor: Value::unknown(),
        }
    }
}

/// The columns and chips of the key switch authorization statement.
#[derive(Clone)]
pub(crate) struct Config {
    commitment: Column<InstanceColumn>,
    pub(crate) hash: Blake2bConfig,
    reduction: ReductionConfig,
    curve: CompleteCurveConfig,
}

impl Circuit<Fp> for KeySwitchAuth {
    type Config = Config;
    type FloorPlanner = SimpleFloorPlanner;

    fn without_witnesses(&self) -> Self {
        Self::unknown()
    }

    fn configure(meta: &mut ConstraintSystem<Fp>) -> Self::Config {
        let commitment = meta.instance_column();
        meta.enable_equality(commitment);
        // No constraint reads the message: the transcript binds it.
        let message = meta.instance_column();
        meta.enable_equality(message);
        let constants = meta.fixed_column();
        meta.enable_constant(constants);
        let advices = core::array::from_fn(|_| meta.advice_column());
        for advice in advices {
            meta.enable_equality(advice);
        }
        let hash =
            Blake2bConfig::configure(meta).with_binary_capture(meta, PRF_EXPAND_PERSONALIZATION);
        Config {
            commitment,
            hash,
            reduction: ReductionConfig::configure(meta),
            curve: CompleteCurveConfig::configure(meta, advices),
        }
    }

    fn synthesize(
        &self,
        config: Self::Config,
        mut layouter: impl Layouter<Fp>,
    ) -> Result<(), Error> {
        config.hash.load_table(&mut layouter)?;
        config.curve.load(&mut layouter)?;
        let keys = legacy_key_limbs(
            // One lane hashes all three derivations: the field circuit only
            // captures them, so a second lane would add columns and no rows.
            &config.hash,
            &config.hash,
            &config.reduction,
            layouter.namespace(|| "ZIP 2005 key derivation"),
            self.sk,
        )?;
        let ak =
            spend_validating_key_x(&config.curve, &config.reduction, &mut layouter, &keys.ask)?;
        let ak = config
            .reduction
            .base_words(layouter.namespace(|| "canonical ak"), &ak)?;
        let commitment = key_commitment(
            &config.hash,
            &mut layouter,
            self.trapdoor,
            [&*ak, &*keys.nk, &*keys.external_rivk],
            self.extra,
        )?;
        for (row, word) in commitment.iter().enumerate() {
            layouter.constrain_instance(word.cell(), config.commitment, row)?;
        }
        Ok(())
    }
}

/// Hash the canonical words of `ak`, `nk` and `rivk_ext` with a witnessed `trapdoor`
/// and `extra`, and return the words of the commitment. The key switch validity
/// statement opens its commitment with this too, so both hash the same preimage.
pub(crate) fn key_commitment(
    hash: &Blake2bConfig,
    layouter: &mut impl Layouter<Fp>,
    trapdoor: Value<[u8; KEY_BYTES]>,
    keys: [&[CheckedWord]; 3],
    extra: Value<[u8; KEY_COMMITMENT_EXTRA_BYTES]>,
) -> Result<[CheckedWord; DIGEST_WORDS], Error> {
    layouter.assign_region(
        || "key commitment",
        |mut region| {
            let mut hasher = Blake2bHasher::new(hash, &mut region)?;
            let trapdoor = hasher.assign_preimage(&trapdoor.transpose_array())?;
            let [ak, nk, rivk_ext] = keys;
            let ak = hasher.encode_words(ak.iter())?;
            let nk = hasher.encode_words(nk.iter())?;
            let rivk_ext = hasher.encode_words(rivk_ext.iter())?;
            let extra = hasher.assign_preimage(&extra.transpose_array())?;
            prf_expand(
                &mut hasher,
                &trapdoor,
                COMMITMENT_DOMAIN,
                &[&ak, &nk, &rivk_ext, &extra],
            )
        },
    )
}

/// The inputs of the statement's BLAKE2b calls, in synthesis order.
pub(crate) fn preimages(
    sk: &SpendingKey,
    fvk: &FullViewingKey,
    extra: &KeyCommitmentExtra,
    trapdoor: &KeyCommitmentTrapdoor,
) -> Vec<Vec<u8>> {
    let key_derivation = |domain| [sk.to_bytes().as_slice(), &[domain]].concat();
    vec![
        key_derivation(ASK_DOMAIN),
        key_derivation(NK_DOMAIN),
        key_derivation(LEGACY_RIVK_DOMAIN),
        commitment_preimage(fvk, extra, trapdoor),
    ]
}

/// The bits of `preimages`, in the order the binary trace takes them. They are
/// allocated once, so a caller that overwrites them leaves no earlier copy behind.
pub(crate) fn preimage_bits(preimages: &[Vec<u8>]) -> Vec<bool> {
    let bytes: usize = preimages.iter().map(Vec::len).sum();
    let mut bits = Vec::with_capacity(bytes * u8::BITS as usize);
    bits.extend(preimages.iter().flat_map(|preimage| message_bits(preimage)));
    bits
}

/// The commitment's words, as a public column holds them.
pub(crate) fn commitment_words(commitment: &KeyCommitment) -> Vec<Fp> {
    commitment
        .to_bytes()
        .as_chunks::<COMMITMENT_WORD_BYTES>()
        .0
        .iter()
        .map(|word| Fp::from(u64::from_le_bytes(*word)))
        .collect()
}

/// The public columns: the commitment's words, then the message's.
pub(crate) fn instance(
    commitment: &KeyCommitment,
    message: &[u8; KEY_SWITCH_AUTH_MESSAGE_BYTES],
) -> Vec<Vec<Fp>> {
    let mut columns = vec![Vec::new(); INSTANCE_COLUMNS];
    columns[COMMITMENT_COLUMN] = commitment_words(commitment);
    columns[MESSAGE_COLUMN] = message
        .as_chunks::<MESSAGE_WORD_BYTES>()
        .0
        .iter()
        .map(|word| Fp::from_u128(u128::from_le_bytes(*word)))
        .collect();
    columns
}

/// Borrows each public column as Hinoki takes it.
pub(crate) fn instance_refs(instance: &[Vec<Fp>]) -> Vec<&[Fp]> {
    instance.iter().map(Vec::as_slice).collect()
}
