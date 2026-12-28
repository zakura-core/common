//! Synthetic transparent-only transactions for signed fixtures and measurements.
//! No shielded component reaches the mock provers.
use ::transparent::{
    address::{Script, TransparentAddress},
    builder::TransparentSigningSet,
    bundle::{self as transparent, MapAuth, OutPoint, TxOut},
    pczt::Unbound,
    pq::{
        ParameterSet,
        bonsai::{self, SigningKey},
        single_key,
        threshold::Threshold,
    },
};
use rand::{SeedableRng, rngs::StdRng};
use std::convert::Infallible;
use zcash_primitives::transaction::{
    Authorized, Transaction, TransactionData,
    builder::{BuildConfig, Builder, BundlePadding, PcztParts, PqSigningRequest},
    fees::zip317,
    pq::pczt::Bundle,
    sighash::{SignableInput, V7SignatureHashes},
    v7::{PqTxOut, V7Fields},
};
use zcash_protocol::{
    consensus::BlockHeight,
    local_consensus::LocalNetwork,
    value::{ZatBalance, Zatoshis},
};
const NU8: u32 = 12;

/// A local network that activates NU8 at [`NU8`] and NU9 one block later.
fn network() -> LocalNetwork {
    let at = |h: u32| Some(BlockHeight::from_u32(h));
    LocalNetwork {
        overwinter: at(1),
        sapling: at(2),
        blossom: at(3),
        heartwood: at(4),
        canopy: at(5),
        nu5: at(6),
        nu6: at(7),
        nu6_1: at(8),
        nu6_2: at(9),
        nu6_3: at(10),
        nu7: at(11),
        nu8: at(NU8),
        nu9: at(NU8 + 1),
    }
}

fn standard(ironwood_anchor: Option<orchard::Anchor>) -> BuildConfig {
    BuildConfig::Standard {
        sapling_anchor: None,
        orchard_anchor: None,
        ironwood_anchor,
        orchard_padding: BundlePadding::DEFAULT,
        ironwood_padding: BundlePadding::DEFAULT,
    }
}

fn transparent_key() -> secp256k1::SecretKey {
    secp256k1::SecretKey::from_secret_bytes([1; 32]).unwrap()
}
pub fn sign_transparent(parts: &mut PcztParts<LocalNetwork>) {
    let tx = effects(parts);
    let coins = parts
        .pq_transparent
        .as_ref()
        .map_or_else(Vec::new, Bundle::coins);
    let sighashes = V7SignatureHashes::new(&tx, &coins).unwrap();
    if let Some(bundle) = parts.transparent.as_mut() {
        for (index, input) in bundle.inputs_mut().iter_mut().enumerate() {
            input
                .sign(
                    index,
                    |input| {
                        *sighashes
                            .signature_hash(&SignableInput::Transparent(input))
                            .unwrap()
                            .as_ref()
                    },
                    &transparent_key(),
                )
                .unwrap();
        }
        bundle.finalize_spends().unwrap();
    }
}
struct Bind;

impl MapAuth<Unbound, transparent::Authorized> for Bind {
    fn map_script_sig(&self, script_sig: zcash_script::script::Sig) -> Script {
        Script::from(&script_sig)
    }
    fn map_authorization(&self, _: Unbound) -> transparent::Authorized {
        transparent::Authorized
    }
}
pub fn extract(parts: &PcztParts<LocalNetwork>) -> Transaction {
    TransactionData::<Authorized>::from_parts_v7_with_pq(
        parts.consensus_branch_id,
        parts.lock_time,
        parts.expiry_height,
        parts
            .transparent
            .as_ref()
            .and_then(|b| b.extract().unwrap())
            .map(|b| b.map_authorization(Bind)),
        None,
        None,
        None,
        fields(parts),
        parts
            .pq_transparent
            .as_ref()
            .and_then(|b| b.extract().unwrap()),
    )
    .unwrap()
    .freeze()
    .unwrap()
}

// All the value removed from the transparent pool pays the fee.
fn fields(parts: &Parts) -> V7Fields {
    let mut result = V7Fields::default();
    result.value_deltas.transparent = ZatBalance::from(parts.fee);
    result.value_deltas.fee = -ZatBalance::from(parts.fee);
    result
}

pub struct PcztEffects;

impl zcash_primitives::transaction::Authorization for PcztEffects {
    type TransparentAuth = transparent::EffectsOnly;
    type SaplingAuth = sapling::bundle::EffectsOnly;
    type OrchardAuth = orchard::bundle::EffectsOnly;
}

pub type Parts = PcztParts<LocalNetwork>;
pub fn effects(parts: &Parts) -> TransactionData<PcztEffects> {
    TransactionData::from_parts_v7_with_pq(
        parts.consensus_branch_id,
        parts.lock_time,
        parts.expiry_height,
        parts
            .transparent
            .as_ref()
            .and_then(|b| b.extract_effects().unwrap()),
        None,
        None,
        None,
        fields(parts),
        parts
            .pq_transparent
            .as_ref()
            .and_then(|b| b.extract_effects().unwrap()),
    )
    .unwrap()
}

pub struct Case {
    pub nu9: bool,
    pub shared: bool,
    pub count: usize,
    pub required: usize,
    pub keys: Vec<SigningKey>,
    pub threshold: Option<Threshold>,
    pub coins: Vec<PqTxOut>,
    pub legacy: Vec<TxOut>,
    pub destination: [u8; 32],
}
const PARAM: ParameterSet = ParameterSet::Bonsai;

pub fn key(seed: u8) -> SigningKey {
    SigningKey::from_seed(bonsai::KeyMode::Regular, &[seed; bonsai::SEED_BYTES])
}
impl Case {
    pub fn new(count: usize, required: usize, owners: usize, distinct: bool, mixed: bool) -> Self {
        let keys: Vec<_> = (0..if distinct { count } else { owners })
            .map(|i| key((i + 1).try_into().unwrap()))
            .collect();
        let threshold = (owners > 1).then(|| {
            let public = keys.iter().map(SigningKey::public_key).collect::<Vec<_>>();
            Threshold::sorted(PARAM, required, public.iter().map(|k| k.as_slice())).unwrap()
        });
        let locks = keys
            .iter()
            .map(|k| {
                threshold.as_ref().map_or_else(
                    || single_key::commitment(PARAM, &k.public_key()).unwrap(),
                    Threshold::commitment,
                )
            })
            .collect::<Vec<_>>();
        let coins = (0..count)
            .map(|i| {
                PqTxOut::new(
                    Zatoshis::const_from_u64(1_000_000 + i as u64),
                    PARAM,
                    locks[i % locks.len()],
                )
            })
            .collect();
        let legacy = if mixed {
            let pk = TransparentSigningSet::new().add_key(transparent_key());
            vec![TxOut::new(
                Zatoshis::const_from_u64(50_000),
                TransparentAddress::from_pubkey(&pk).script().into(),
            )]
        } else {
            vec![]
        };
        Self {
            nu9: false,
            shared: false,
            count,
            required,
            keys,
            threshold,
            coins,
            legacy,
            destination: single_key::commitment(PARAM, &key(200).public_key()).unwrap(),
        }
    }
    pub fn on_nu9(mut self, shared: bool) -> Self {
        self.nu9 = true;
        self.shared = shared;
        self
    }
    pub fn inputs(&self) -> (Builder<LocalNetwork, ()>, TransparentSigningSet) {
        let mut b = Builder::new(
            network(),
            (NU8 + u32::from(self.nu9)).into(),
            standard(None),
        );
        let mut set = TransparentSigningSet::new();
        if let Some(coin) = self.legacy.first() {
            b.add_transparent_p2pkh_input(
                set.add_key(transparent_key()),
                OutPoint::new([1; 32], 0),
                coin.clone(),
            )
            .unwrap();
        }
        for (i, coin) in self.coins.iter().enumerate() {
            let point = Self::pq_outpoint(i);
            if let Some(t) = &self.threshold {
                b.add_transparent_pq_threshold_input::<Infallible>(t, point, *coin)
                    .unwrap();
            } else {
                b.add_transparent_pq_input_external::<Infallible>(
                    &self.keys[i % self.keys.len()].public_key(),
                    point,
                    *coin,
                )
                .unwrap();
            }
        }
        if self.shared {
            b.share_pq_authorization().unwrap();
        }
        (b, set)
    }
    pub fn build(&self) -> (Builder<LocalNetwork, ()>, TransparentSigningSet) {
        self.with_rule(&zip317::FeeRule::standard())
    }
    pub fn with_rule(
        &self,
        rule: &zip317::FeeRule,
    ) -> (Builder<LocalNetwork, ()>, TransparentSigningSet) {
        let (mut b, set) = self.inputs();
        #[allow(deprecated)]
        let fee = b.get_fee(rule).unwrap();
        let total = self
            .coins
            .iter()
            .map(PqTxOut::value)
            .chain(self.legacy.iter().map(TxOut::value))
            .map(Zatoshis::into_u64)
            .sum::<u64>();
        b.add_transparent_pq_output::<Infallible>(
            PARAM,
            &self.destination,
            Zatoshis::from_u64(total - fee.into_u64()).unwrap(),
        )
        .unwrap();
        (b, set)
    }
    pub fn parts(&self) -> Parts {
        self.build()
            .0
            .build_for_pczt(StdRng::seed_from_u64(1), &zip317::FeeRule::standard())
            .unwrap()
            .pczt_parts
    }
    pub fn partial(&self, parts: &Parts, owner: usize) -> Bundle {
        let mut bundle = parts.pq_transparent.clone().unwrap();
        bundle
            .sign(&effects(parts), |r: &PqSigningRequest| {
                let k = if self.threshold.is_some() {
                    &self.keys[owner]
                } else {
                    &self.keys[r.pq_input() % self.keys.len()]
                };
                Ok::<_, Infallible>(
                    (k.public_key() == r.public_key())
                        .then(|| k.sign(r.digest(), r.signing_context()).unwrap()),
                )
            })
            .unwrap();
        bundle
    }
    pub fn combined(&self, parts: &Parts) -> Bundle {
        (0..self.required)
            .map(|i| self.partial(parts, i))
            .reduce(|a, b| a.merge(b).unwrap())
            .unwrap()
    }
    pub fn finalize(&self, parts: &mut Parts) {
        sign_transparent(parts);
        let tx = effects(parts);
        parts
            .pq_transparent
            .as_mut()
            .unwrap()
            .finalize_spends(&tx)
            .unwrap();
    }
    /// Each PQ coin with the outpoint that [`Self::inputs`] spends it at.
    pub fn pq_coins(&self) -> Vec<(OutPoint, PqTxOut)> {
        self.coins
            .iter()
            .enumerate()
            .map(|(i, coin)| (Self::pq_outpoint(i), *coin))
            .collect()
    }
    fn pq_outpoint(index: usize) -> OutPoint {
        OutPoint::new([2; 32], index as u32)
    }
    pub fn verify(&self, tx: &Transaction) {
        let prepared = tx
            .prepare_pq_inputs(&self.legacy, &self.pq_coins())
            .unwrap();
        prepared.verify_all().unwrap();
    }
}

// Both kinds of v7 input include an outpoint, sequence and two sighash bytes.
pub fn input_bytes(script: &Script) -> usize {
    36 + 4 + 2 + script.serialized_size()
}

pub fn fee_actions<'a>(
    legacy: impl IntoIterator<Item = &'a Script>,
    pq_bytes: usize,
    output_bytes: usize,
) -> usize {
    let legacy_bytes: usize = legacy.into_iter().map(input_bytes).sum();
    (pq_bytes + 5 * legacy_bytes)
        .div_ceil(800)
        .max(output_bytes.div_ceil(34))
        .max(2)
}

pub fn encode(tx: &Transaction) -> Vec<u8> {
    let mut bytes = vec![];
    tx.write(&mut bytes).unwrap();
    bytes
}
