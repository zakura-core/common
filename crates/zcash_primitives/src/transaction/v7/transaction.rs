//! Conversion between a v7 [`TransactionData`] and its [`Envelope`].
//!
//! [`TransactionData`] represents the bundles ZIP 248 registers. Decoding rejects a
//! transaction it cannot represent: one with an unregistered pair, an entry in a map
//! the registry forbids for that pair, a bundle without the authorizing data it needs,
//! or an unsupported sighash encoding. Such a transaction can still be parsed with
//! [`Envelope::read`] and identified with [`Envelope::txid`].
//!
//! Legacy transparent inputs and shielded signatures require sighash variant 0.
//! PQ inputs must all select variant 0 or all select variant 1, with no associated
//! data. [`TransactionData::check_v7_transaction_rules`] checks whether the branch
//! and input layout allow shared authorization.
//!
//! Decoding also enforces the other ZIP 248 bundle-local rules: those on each bundle's own
//! fields, such as the coinbase bundle's, and those [`TransactionData::from_parts_v7`]
//! checks, such as that a value pool delta has its effecting bundle. The exception is the
//! rule that transparent signatures use `SIGHASH_ALL`, which only script verification can
//! check (under `zcash_script`'s `Flags::SigHashAllOnly` for a legacy script, and under the
//! post-quantum rules, which allow `SIGHASH_ALL` alone, for a post-quantum output). Decoding
//! leaves the rules that relate bundles to each other's values or to the chain to full
//! validators: for example, that the deltas balance, and the sign of the fee.
//! [`TransactionData::check_v7_transaction_rules`] checks those of them that need only
//! the transaction.

use alloc::vec::Vec;
use corez::io::{self, Read, Write};

use zcash_protocol::{
    consensus::{BlockHeight, BranchId},
    value::ZatBalance,
};

use super::{
    coinbase::CoinbaseBundle,
    envelope::{BundleData, Envelope, Header},
    fields::{
        IronwoodBundle, JoinSplitData, OrchardBundle, SaplingBundle, ShieldedBalances, V7Fields,
        ValueDeltas, WithdrawalData, value_pool_deltas,
    },
    registry::{BundleId, BundleType, Registration},
    rules::BundleRuleError,
    transparent,
};
use crate::transaction::{
    Authorized, Transaction, TransactionData, TxVersion,
    components::{orchard as orchard_serialization, sapling as sapling_serialization},
};

impl Transaction {
    /// Decode a complete V7 envelope, explicitly including experimental NU9
    /// recovery. The ordinary [Self::read] path continues to reject recovery.
    ///
    /// This checks structure, not proofs or network activation. A node must
    /// separately require Regtest activation at the candidate height and check
    /// the branch, anchors, spent nullifiers and proofs before admission.
    pub fn from_v7_envelope_with_recovery(envelope: Envelope) -> io::Result<Self> {
        if (envelope.effect_bundles().iter()).any(|b| b.bundle == BundleId::BONSAI_JOINSPLIT) {
            return Ok(super::bonsai_joinsplit::read(&envelope)?);
        }
        let (withdrawal, balance) = match envelope.recovery_bundles() {
            Ok(None) => return from_envelope(envelope, None)?.freeze(),
            Err(_) => return Err(invalid("invalid NU9 recovery bundles")),
            Ok(Some(checked)) => checked.into_metadata(),
        };
        let mut fields = V7Fields::default();
        fields.value_deltas.fee = ZatBalance::from_i64(envelope.value_pool_delta(BundleType::FEE))
            .map_err(|_| invalid("recovery fee out of range"))?;
        let (header, _, mut effects, mut auth) = envelope.into_parts();
        // The checked maps end in the JoinSplit. A withdrawal, when present,
        // occupies the preceding entry in both maps.
        let mut pop_proof = || {
            auth.pop()
                .map(|a| a.data)
                .ok_or_else(|| invalid("missing proof"))
        };
        let ironwood_bundle = Some(IronwoodBundle::JoinSplit(JoinSplitData {
            effects: effects
                .pop()
                .ok_or_else(|| invalid("missing JoinSplit"))?
                .data,
            proof: pop_proof()?,
            balance,
        }));
        let (sapling_bundle, orchard_bundle) = match withdrawal {
            Some(w) => {
                let data = WithdrawalData {
                    fields: w.fields,
                    balance: w.balance,
                    proof: pop_proof()?,
                };
                match w.source {
                    super::WithdrawalSource::Sapling => {
                        (Some(SaplingBundle::Withdrawal(data)), None)
                    }
                    super::WithdrawalSource::Orchard => {
                        (None, Some(OrchardBundle::Withdrawal(data)))
                    }
                }
            }
            None => (None, None),
        };
        TransactionData {
            version: TxVersion::V7,
            branch: BranchId::Nu9.into(),
            lock_time: 0,
            expiry_height: header.expiry_height.into(),
            transparent_bundle: None,
            sprout_bundle: None,
            sapling_bundle,
            orchard_bundle,
            ironwood_bundle,
            v7: Some(fields),
            pq: None,
        }
        .freeze()
    }
}

/// Reads a v7 transaction whose `header` and `nVersionGroupId` fields have already been
/// read.
pub(crate) fn read<R: Read>(
    reader: R,
    expected: Option<crate::transaction::TransactionBranch>,
) -> io::Result<TransactionData<Authorized>> {
    from_envelope(Envelope::read_after_version(reader)?, expected)
}

/// Writes a v7 transaction.
pub(crate) fn write<W: Write>(tx: &TransactionData<Authorized>, writer: W) -> io::Result<()> {
    to_envelope(tx)?.write(writer)
}

fn from_envelope(
    envelope: Envelope,
    expected: Option<crate::transaction::TransactionBranch>,
) -> io::Result<TransactionData<Authorized>> {
    let header = *envelope.header();
    let branch =
        crate::transaction::TransactionBranch::decode(header.consensus_branch_id, expected)
            .map_err(|_| invalid("unknown consensus branch ID"))?;
    if !TxVersion::V7.valid_in_branch(branch.rules()) {
        return Err(invalid(
            "v7 transactions are not valid in this consensus branch",
        ));
    }

    let (_, deltas, effects, auths) = envelope.into_parts();
    let mut value_deltas = ValueDeltas::default();
    let mut shielded = ShieldedBalances::default();
    for delta in &deltas {
        check_registered(delta.bundle, |r| r.value_pool_delta)?;
        let value = ZatBalance::from_i64(delta.value.get())
            .map_err(|_| invalid("value pool delta is out of range"))?;
        *match delta.bundle {
            BundleId::TRANSPARENT => &mut value_deltas.transparent,
            BundleId::COINBASE => &mut value_deltas.coinbase,
            BundleId::SAPLING => &mut shielded.sapling,
            BundleId::ORCHARD => &mut shielded.orchard,
            BundleId::IRONWOOD => &mut shielded.ironwood,
            BundleId::FEE => &mut value_deltas.fee,
            BundleId::NSM => &mut value_deltas.nsm,
            _ => return Err(invalid("unsupported value pool delta")),
        } = value;
    }
    for effect in &effects {
        check_registered(effect.bundle, |r| r.effecting)?;
    }
    for auth in &auths {
        check_registered(auth.bundle, |r| r.authorizing)?;
    }
    let auth = |bundle_type: BundleType| {
        auths
            .binary_search_by_key(&bundle_type, |b| b.bundle.bundle_type)
            .ok()
            .map(|i| &auths[i])
    };
    let effect = |bundle_type: BundleType| {
        effects
            .binary_search_by_key(&bundle_type, |b| b.bundle.bundle_type)
            .ok()
            .map(|i| &effects[i])
    };

    // The legacy and post-quantum transparent inputs and outputs share one payload.
    // ZIP 248 takes the lock time to be 0 when the bundle has no inputs, and so encodes
    // none.
    let (transparent::Parts { bundle, pq }, lock_time) = effect(BundleType::TRANSPARENT)
        .map(|effect| transparent_bundle(effect, auth(BundleType::TRANSPARENT)))
        .transpose()?
        .unwrap_or_default();

    let coinbase_bundle = effect(BundleType::COINBASE)
        .map(|effect| effect.decode(CoinbaseBundle::read))
        .transpose()?;

    let sapling_bundle = shielded_bundle(
        BundleType::SAPLING,
        effect(BundleType::SAPLING),
        auth(BundleType::SAPLING),
        shielded.sapling,
        |effect, auth, value_balance| {
            let effects = effect.decode(|r| sapling_serialization::V7Effects::read(r))?;
            let auth = auth.decode(|r| effects.read_auth(r))?;
            effects.into_bundle(auth, value_balance)
        },
    )?;
    let orchard_bundle = orchard_protocol_bundle(
        BundleType::ORCHARD,
        branch.rules(),
        effect(BundleType::ORCHARD),
        auth(BundleType::ORCHARD),
        shielded.orchard,
    )?;
    let ironwood_bundle = orchard_protocol_bundle(
        BundleType::IRONWOOD,
        branch.rules(),
        effect(BundleType::IRONWOOD),
        auth(BundleType::IRONWOOD),
        shielded.ironwood,
    )?;

    TransactionData::from_parts_v7_with_pq(
        branch,
        lock_time,
        BlockHeight::from_u32(header.expiry_height),
        bundle,
        sapling_bundle,
        orchard_bundle,
        ironwood_bundle,
        V7Fields {
            value_deltas,
            coinbase_bundle,
        },
        pq,
    )
    .map_err(rule_violation)
}

/// Decodes the transparent bundle, which has authorizing data exactly when it has inputs, and
/// its lock time.
pub(super) fn transparent_bundle(
    effect: &BundleData,
    auth: Option<&BundleData>,
) -> io::Result<(transparent::Parts, u32)> {
    let effects = effect.decode(|r| transparent::Effects::read(r))?;
    let lock_time = effects.lock_time();
    let input_auth = match (effects.has_inputs(), auth) {
        (true, Some(auth)) => auth.decode(|r| effects.read_auth(r))?,
        (false, None) => effects.read_auth(&[][..])?,
        (true, None) => return Err(missing_auth(BundleType::TRANSPARENT)),
        (false, Some(_)) => {
            return Err(invalid(
                "a v7 transparent bundle without inputs has no authorizing data",
            ));
        }
    };
    Ok((effects.into_parts(input_auth)?, lock_time))
}

/// Decodes a Sapling, Orchard, or Ironwood bundle, which has both effecting and
/// authorizing data, and whose balancing value is its entry in `mValuePoolDeltas`.
fn shielded_bundle<B>(
    bundle_type: BundleType,
    effect: Option<&BundleData>,
    auth: Option<&BundleData>,
    value_balance: ZatBalance,
    decode: impl FnOnce(&BundleData, &BundleData, ZatBalance) -> io::Result<B>,
) -> io::Result<Option<B>> {
    match (effect, auth) {
        (Some(effect), Some(auth)) => decode(effect, auth, value_balance).map(Some),
        (Some(_), None) => Err(missing_auth(bundle_type)),
        // The parsing rules already rule out authorizing data without effecting data.
        (None, _) if value_balance == ZatBalance::zero() => Ok(None),
        // The typed bundle carries the delta as its value balance, so the delta has
        // nowhere to go without it.
        (None, _) => Err(rule_violation(BundleRuleError::DeltaWithoutBundle(
            bundle_type,
        ))),
    }
}

/// Decodes an Orchard or Ironwood bundle using the variant in its effecting entry.
fn orchard_protocol_bundle(
    bundle_type: BundleType,
    consensus_branch_id: BranchId,
    effect: Option<&BundleData>,
    auth: Option<&BundleData>,
    value_balance: ZatBalance,
) -> io::Result<Option<orchard::Bundle<orchard::bundle::Authorized, ZatBalance>>> {
    shielded_bundle(
        bundle_type,
        effect,
        auth,
        value_balance,
        |effect, auth, value_balance| {
            let bundle_version = orchard_serialization::bundle_version_for_branch(
                consensus_branch_id,
                orchard_pool(bundle_type),
            )
            .ok_or_else(|| invalid("the Orchard-protocol pool is not active in this branch"))?;
            let effects = effect.decode(|r| orchard_serialization::V7Effects::read(r))?;
            let auth = auth.decode(|r| effects.read_auth(r))?;
            effects.into_bundle(auth, value_balance, bundle_version)
        },
    )
}

fn orchard_pool(bundle_type: BundleType) -> orchard::ValuePool {
    match bundle_type {
        BundleType::ORCHARD => orchard::ValuePool::Orchard,
        BundleType::IRONWOOD => orchard::ValuePool::Ironwood,
        _ => unreachable!("only the Orchard and Ironwood bundles use the Orchard protocol"),
    }
}

/// Encodes a v7 transaction as an envelope with every payload filled in.
fn to_envelope(tx: &TransactionData<Authorized>) -> io::Result<Envelope> {
    let fields = tx
        .v7
        .as_ref()
        .expect("only v7 transaction data is written in the v7 format");
    let shielded = tx.shielded_balances();

    let mut effects = Vec::new();
    let mut auths = Vec::new();
    if transparent::has_effects(tx) {
        effects.push(payload(BundleId::TRANSPARENT, |w| {
            transparent::write_effects(w, tx)
        })?);
        if transparent::has_auth(tx) {
            auths.push(payload(BundleId::TRANSPARENT, |w| {
                transparent::write_auth(w, tx)
            })?);
        }
    }
    if let Some(coinbase) = &fields.coinbase_bundle {
        effects.push(payload(BundleId::COINBASE, |w| coinbase.write(w))?);
    }
    if let Some(bundle) = tx.sapling_bundle() {
        effects.push(payload(BundleId::SAPLING, |w| {
            sapling_serialization::write_v7_effects(w, bundle)
        })?);
        auths.push(payload(BundleId::SAPLING, |w| {
            sapling_serialization::write_v7_auth(w, bundle)
        })?);
    }
    for (id, bundle) in [
        (BundleId::ORCHARD, tx.orchard_bundle()),
        (shielded.ironwood_bundle, tx.ironwood_bundle()),
    ] {
        // Decoding derives the bundle version from the pool and branch, and every
        // transaction's bundles have that version, so the bundle round-trips.
        if let Some(bundle) = bundle {
            effects.push(payload(id, |w| {
                orchard_serialization::write_v7_effects(w, bundle)
            })?);
            auths.push(payload(id, |w| {
                orchard_serialization::write_v7_auth(w, bundle)
            })?);
        }
    }

    if let Some(recovery) = tx.recovery_bundles() {
        let mut append = |bundle, effect: &[u8], proof: &[u8]| {
            effects.push(BundleData {
                bundle,
                data: effect.to_vec(),
            });
            auths.push(BundleData {
                bundle,
                data: proof.to_vec(),
            });
        };
        if let Some(w) = recovery.withdrawal() {
            append(w.bundle(), w.effects(), w.proof());
        }
        let j = recovery.joinsplit();
        append(BundleId::IRONWOOD_JOINSPLIT, j.effects(), j.proof());
    }
    if let Some(bundle) = tx.orchard_key_switch() {
        let id = BundleId::ORCHARD_KEY_SWITCH;
        effects.push(payload(id, |w| bundle.write_effects(w))?);
        auths.push(payload(id, |w| bundle.write_auth(w))?);
    }
    if let Some(bundle) = tx.bonsai_joinsplits() {
        let id = BundleId::BONSAI_JOINSPLIT;
        effects.push(payload(id, |w| bundle.write_effects(w))?);
        auths.push(payload(id, |w| bundle.write_auth(w))?);
    }
    Envelope::new(
        Header {
            consensus_branch_id: tx.branch.raw(),
            expiry_height: tx.expiry_height.into(),
        },
        value_pool_deltas(&fields.value_deltas, &shielded),
        effects,
        auths,
    )
    .map_err(|e| io::Error::new(io::ErrorKind::InvalidInput, e))
}

fn payload(
    bundle: BundleId,
    write: impl FnOnce(&mut Vec<u8>) -> io::Result<()>,
) -> io::Result<BundleData> {
    let mut data = Vec::new();
    write(&mut data)?;
    Ok(BundleData { bundle, data })
}

/// Checks that `bundle` is registered for v7, and that the registry permits it in the
/// map `permitted` selects.
fn check_registered(
    bundle: BundleId,
    permitted: impl FnOnce(&Registration) -> bool,
) -> io::Result<()> {
    if bundle.is_recovery() {
        return Err(invalid("recovery requires explicit opt-in"));
    }
    match bundle.registration() {
        Some(registration) if permitted(&registration) => Ok(()),
        Some(_) => Err(invalid(
            "the v7 bundle registry does not permit this map entry",
        )),
        None => Err(invalid("the v7 bundle is not registered")),
    }
}

fn missing_auth(bundle_type: BundleType) -> io::Error {
    io::Error::new(
        io::ErrorKind::InvalidData,
        alloc::format!("v7 bundle type {bundle_type} needs authorizing data"),
    )
}

fn invalid(message: &'static str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, message)
}

fn rule_violation(error: BundleRuleError) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, error)
}
