//! Derive the legacy key components that the join-split binds to `sk`.

use alloc::vec::Vec;

use crate::constants::fixed_bases::spend_auth_g::generator as spend_auth_generator;

use crate::backend::halo2_gadgets::{
    ecc::chip::CompleteCurveConfig,
    utilities::hinoki::{
        blake2b::{Blake2bConfig, Blake2bHasher, CheckedNibble, DIGEST_WORDS},
        reduction::{CanonicalWords, CheckedWord, ReductionConfig},
    },
};

use super::prf_expand::{ASK_DOMAIN, LEGACY_RIVK_DOMAIN, NK_DOMAIN, prf_expand};
use crate::backend::halo2_proofs::{
    circuit::{AssignedCell, Layouter, Value},
    plonk::Error,
};
use crate::backend::pasta_curves::pallas::{Base as Fp, Scalar};
use crate::hardware_wallet::KEY_BYTES;

type Cell = AssignedCell<Fp, Fp>;

/// Derive the x-coordinate of the nonidentity spend validating point.
pub(crate) fn spend_validating_key_x(
    curve: &CompleteCurveConfig,
    reduction: &ReductionConfig,
    layouter: &mut impl Layouter<Fp>,
    ask: &[CheckedWord],
) -> Result<Cell, Error> {
    let ask = reduction.limb_bits(layouter.namespace(|| "ask bits"), ask)?;
    let ak = curve.multiply(layouter.namespace(|| "ak"), spend_auth_generator(), &ask)?;
    // ZIP 2005 requires a nonidentity point. On Pallas only the gadget's
    // encoding of the identity has y = 0.
    reduction.require_nonzero(layouter.namespace(|| "nonidentity ak"), &ak.y())?;
    Ok(ak.x())
}

/// Canonical radix-2^64 limbs. The scalar and base values use distinct moduli.
pub(crate) struct LegacyKeyLimbs {
    pub(crate) ask: CanonicalWords<Scalar>,
    pub(crate) nk: CanonicalWords<Fp>,
    pub(crate) external_rivk: CanonicalWords<Scalar>,
}

/// The spending-key cells shared by its PRFs, and the two digests that
/// derive spend authority and nullifier derivation.
pub(in crate::pq_shielded) struct SpendingKeyDigests {
    pub(in crate::pq_shielded) key: Vec<CheckedNibble>,
    pub(in crate::pq_shielded) ask: [CheckedWord; DIGEST_WORDS],
    pub(in crate::pq_shielded) nk: [CheckedWord; DIGEST_WORDS],
}

pub(in crate::pq_shielded) fn spending_key_digests(
    hash: &Blake2bConfig,
    layouter: &mut impl Layouter<Fp>,
    spending_key: Value<[u8; KEY_BYTES]>,
) -> Result<SpendingKeyDigests, Error> {
    layouter.assign_region(
        || "ZIP 2005 ask and nk PRFs",
        |mut region| {
            let mut hasher = Blake2bHasher::new(hash, &mut region)?;
            let key = hasher.assign_preimage(&spending_key.transpose_array())?;
            let ask = prf_expand(&mut hasher, &key, ASK_DOMAIN, &[])?;
            let nk = prf_expand(&mut hasher, &key, NK_DOMAIN, &[])?;
            Ok(SpendingKeyDigests { key, ask, nk })
        },
    )
}

/// Derive `ask`, `nk` and the external `rivk` from the spending key, as canonical
/// limbs. `randomness_hash` is the lane that hashes the external `rivk`.
pub(crate) fn legacy_key_limbs(
    hash: &Blake2bConfig,
    randomness_hash: &Blake2bConfig,
    reduction: &ReductionConfig,
    mut layouter: impl Layouter<Fp>,
    spending_key: Value<[u8; KEY_BYTES]>,
) -> Result<LegacyKeyLimbs, Error> {
    let SpendingKeyDigests { key, ask, nk } =
        spending_key_digests(hash, &mut layouter, spending_key)?;
    // Hash the same constrained spending-key nibbles in the second lane.
    let rivk_hash = layouter.assign_region(
        || "ZIP 2005 external rivk PRF",
        |mut region| {
            let mut hasher = Blake2bHasher::new(randomness_hash, &mut region)?;
            prf_expand(&mut hasher, &key, LEGACY_RIVK_DOMAIN, &[])
        },
    )?;

    Ok(LegacyKeyLimbs {
        ask: reduction.reduce::<Scalar>(layouter.namespace(|| "ask mod Fq"), &ask)?,
        nk: reduction.reduce::<Fp>(layouter.namespace(|| "nk mod Fp"), &nk)?,
        external_rivk: reduction
            .reduce::<Scalar>(layouter.namespace(|| "legacy rivk mod Fq"), &rivk_hash)?,
    })
}

/// Hash `key`, `ak` and `nk` under `domain` to incoming-viewing-key randomness, for the
/// caller to reduce: the internal or a one-time one from `rivk_ext`, or `rivk_ext` from
/// `qk`. The message of a one-time one ends with `suffix`, whose bytes the prover chooses.
pub(crate) fn rivk_digest(
    hash: &Blake2bConfig,
    mut layouter: impl Layouter<Fp>,
    domain: u8,
    key: &[CheckedWord],
    ak_words: &[CheckedWord],
    nk_words: &[CheckedWord],
    suffix: &[Value<u8>],
) -> Result<[CheckedWord; DIGEST_WORDS], Error> {
    layouter.assign_region(
        || "rivk PRF",
        |mut region| {
            let mut hasher = Blake2bHasher::new(hash, &mut region)?;
            let key = hasher.encode_words(key.iter())?;
            let ak = hasher.encode_words(ak_words.iter())?;
            let nk = hasher.encode_words(nk_words.iter())?;
            let suffix = hasher.assign_preimage(suffix)?;
            prf_expand(&mut hasher, &key, domain, &[&ak, &nk, &suffix])
        },
    )
}

#[cfg(all(test, feature = "pq-shielded-proofs"))]
mod tests {
    use alloc::{vec, vec::Vec};

    use proptest::{
        strategy::{Strategy, ValueTree},
        test_runner::TestRunner,
    };

    use super::*;
    use crate::backend::ff::{Field, PrimeField};
    use crate::backend::halo2_gadgets::utilities::hinoki::reduction::le_words;
    use crate::backend::halo2_proofs::{
        circuit::SimpleFloorPlanner,
        dev::MockProver,
        plonk::{Circuit, Column, ConstraintSystem, Instance},
    };
    use crate::{
        NoteVersion,
        builder::testing::arb_spendable_note,
        keys::{FullViewingKey, Scope, SpendingKey},
        value::NoteValue,
    };

    struct LegacyKeys {
        spending_key: Value<[u8; KEY_BYTES]>,
        zero_ask: bool,
    }

    impl Circuit<Fp> for LegacyKeys {
        type Config = (
            Blake2bConfig,
            ReductionConfig,
            CompleteCurveConfig,
            Column<Instance>,
        );
        type FloorPlanner = SimpleFloorPlanner;

        fn without_witnesses(&self) -> Self {
            Self {
                spending_key: Value::unknown(),
                zero_ask: self.zero_ask,
            }
        }

        fn configure(meta: &mut ConstraintSystem<Fp>) -> Self::Config {
            let instance = meta.instance_column();
            meta.enable_equality(instance);
            let constants = meta.fixed_column();
            meta.enable_constant(constants);
            let advices = core::array::from_fn(|_| meta.advice_column());
            for advice in advices {
                meta.enable_equality(advice);
            }
            (
                Blake2bConfig::configure(meta),
                ReductionConfig::configure(meta),
                CompleteCurveConfig::configure(meta, advices),
                instance,
            )
        }

        fn synthesize(
            &self,
            (hash, reduction, curve, instance): Self::Config,
            mut layouter: impl Layouter<Fp>,
        ) -> Result<(), Error> {
            hash.load_table(&mut layouter)?;
            let limbs = legacy_key_limbs(
                &hash,
                &hash,
                &reduction,
                layouter.namespace(|| "legacy key derivation"),
                self.spending_key,
            )?;
            curve.load(&mut layouter)?;
            let zero;
            let ask: &[CheckedWord] = if self.zero_ask {
                zero = reduction.witness_words(
                    &mut layouter,
                    "zero ask limb",
                    Value::known(le_words(Scalar::ZERO.to_repr())),
                )?;
                &zero
            } else {
                &limbs.ask
            };
            let ak_x = spend_validating_key_x(&curve, &reduction, &mut layouter, ask)?;
            for (row, cell) in core::iter::once(&ak_x)
                .chain(limbs.nk.iter().map(|word| &**word))
                .chain(limbs.external_rivk.iter().map(|word| &**word))
                .enumerate()
            {
                layouter.constrain_instance(cell.cell(), instance, row)?;
            }
            Ok(())
        }
    }

    // Three BLAKE2b compressions and their respective canonical reductions.
    const ROW_LOG: u32 = 16;

    fn legacy_key_fixture() -> (SpendingKey, Vec<Fp>) {
        let (sk, _, _, _) = arb_spendable_note(NoteValue::ZERO, NoteVersion::V3)
            .new_tree(&mut TestRunner::deterministic())
            .unwrap()
            .current();
        let fvk = FullViewingKey::from(&sk);
        let ak = Fp::from_repr(fvk.to_bytes()[..KEY_BYTES].try_into().unwrap()).unwrap();
        let mut expected = vec![ak];
        expected.extend(
            [
                fvk.nk().inner().to_repr(),
                fvk.rivk(Scope::External).inner().to_repr(),
            ]
            .into_iter()
            .flat_map(le_words)
            .map(Fp::from),
        );
        (sk, expected)
    }

    #[test]
    fn matches_legacy_orchard_key_prfs() {
        let (sk, expected) = legacy_key_fixture();
        let circuit = LegacyKeys {
            spending_key: Value::known(*sk.to_bytes()),
            zero_ask: false,
        };
        MockProver::run(ROW_LOG, &circuit, vec![expected])
            .unwrap()
            .assert_satisfied();
    }

    #[test]
    fn rejects_zero_ask() {
        let (sk, mut expected) = legacy_key_fixture();
        // Supply zero after the hash and use the identity's x-coordinate.
        // All other public inputs still match their derivations from sk.
        expected[0] = Fp::ZERO;
        let circuit = LegacyKeys {
            spending_key: Value::known(*sk.to_bytes()),
            zero_ask: true,
        };
        assert!(
            MockProver::run(ROW_LOG, &circuit, vec![expected])
                .unwrap()
                .verify()
                .is_err()
        );
    }
}
