//! The ZIP 248 transparent bundle encoding, bundle type 0, variant 0.
//!
//! The bundle carries legacy transparent inputs and outputs and, after them, the
//! post-quantum (PQ) inputs and outputs:
//!
//! - effecting data: the legacy input and output lists, then a `compactSize` PQ input
//!   count and the PQ inputs, then a `compactSize` PQ output count and the PQ outputs.
//!   The entry is omitted exactly when all four counts are zero, and decoding rejects an
//!   entry whose four counts are all zero.
//! - authorizing data, present exactly when there is a legacy or a PQ input: the legacy
//!   inputs' `sighashInfo` and `scriptSig`, then the PQ inputs' in the same form. No
//!   count precedes either list: the effecting data fixes both.
//!
//! The PQ lists are always encoded and digested. Without the `pq` feature both counts
//! must be zero, and a payload with a PQ input or output does not decode, so a parser
//! that does not know the PQ rules fails closed. A transaction without PQ inputs or
//! outputs then has the same encoding and digests in both builds.
//!
//! `transparent_effects_digest` is the BLAKE2b-256 hash, personalized with
//! `ZTxIdTranspaHash`, of the legacy `prevouts_digest`, `sequence_digest` and
//! `outputs_digest` followed by the PQ effects digest, and `transparent_auth_digest` the
//! BLAKE2b-256 hash, personalized with `ZTxAuthTransHash`, of the legacy inputs'
//! authorizing fields followed by the PQ auth digest. The PQ effects digest is the
//! BLAKE2b-256 hash, personalized with `ZTxIdPqTrnspHash`, of the PQ lists' effecting
//! encoding (from the PQ input count to the last PQ output), and the PQ auth digest the
//! BLAKE2b-256 hash, personalized with `ZTxAuthPqTrnHash`, of the PQ inputs' authorizing
//! encoding.

use alloc::vec::Vec;
use corez::io::{self, Read, Write};

use blake2b_simd::{Hash as Blake2bHash, State};

use ::transparent::{
    address::Script,
    bundle::{self as transparent, OutPoint, TxIn, TxOut},
};
use zcash_protocol::encoding::{Array, CompactSize, Vector};

#[cfg(feature = "pq")]
use super::pq::{self, PqParts};
use super::{
    digest::hasher,
    sighash_info::{self, SighashInfo},
};
use crate::{
    encoding::{ReadBytesExt, StateWrite, WriteBytesExt},
    transaction::{
        Authorization, Authorized, TransactionData, TransparentDigests,
        txid::{
            self, ZCASH_TRANSPARENT_HASH_PERSONALIZATION,
            ZCASH_TRANSPARENT_SCRIPTS_HASH_PERSONALIZATION,
        },
    },
};

/// The PQ effects digest, over the PQ lists of the effecting data.
pub(crate) const PQ_EFFECTS_PERSONALIZATION: &[u8; 16] = b"ZTxIdPqTrnspHash";
/// The PQ auth digest, over the PQ inputs' authorizing data.
pub(crate) const PQ_AUTH_PERSONALIZATION: &[u8; 16] = b"ZTxAuthPqTrnHash";

/// Returns `true` if a v7 transaction's transparent bundle has effects, and so an entry
/// in `mEffectBundles`: a legacy or PQ input or output.
pub(crate) fn has_effects<A: Authorization>(tx: &TransactionData<A>) -> bool {
    tx.transparent_bundle
        .as_ref()
        .is_some_and(has_legacy_effects)
        || has_pq_effects(tx)
}

/// Returns `true` if a v7 transaction's transparent bundle has authorizing data, and so
/// an entry in `mAuthBundles`: exactly when it has a legacy or PQ input.
pub(crate) fn has_auth<A: Authorization>(tx: &TransactionData<A>) -> bool {
    tx.transparent_bundle
        .as_ref()
        .is_some_and(|b| !b.vin.is_empty())
        || pq_input_count(tx) > 0
}

/// Returns `true` if a legacy transparent bundle has an input or an output. Typed v7
/// data drops one that has neither.
pub(crate) fn has_legacy_effects<A: transparent::Authorization>(
    bundle: &transparent::Bundle<A>,
) -> bool {
    !(bundle.vin.is_empty() && bundle.vout.is_empty())
}

/// Returns `true` if a v7 transaction has a PQ input or output, which it never has
/// without the `pq` feature.
#[allow(unused_variables)]
pub(crate) fn has_pq_effects<A: Authorization>(tx: &TransactionData<A>) -> bool {
    #[cfg(feature = "pq")]
    return tx.pq.as_ref().is_some_and(|parts| !parts.is_empty());
    #[cfg(not(feature = "pq"))]
    false
}

/// The number of PQ inputs of a v7 transaction, zero without the `pq` feature.
#[allow(unused_variables)]
pub(crate) fn pq_input_count<A: Authorization>(tx: &TransactionData<A>) -> usize {
    #[cfg(feature = "pq")]
    return tx.pq.as_ref().map_or(0, |parts| parts.inputs().len());
    #[cfg(not(feature = "pq"))]
    0
}

/// The PQ lists of an effecting payload.
#[cfg(feature = "pq")]
type PqEffects = pq::Effects;

/// The PQ lists of an effecting payload, which without the `pq` feature must be empty.
#[cfg(not(feature = "pq"))]
struct PqEffects;

#[cfg(not(feature = "pq"))]
impl PqEffects {
    /// Reads the PQ input and output counts, rejecting any that is not zero: without the
    /// `pq` feature nothing could check a PQ input or output, so its transaction does not
    /// decode.
    fn read<R: Read>(mut reader: R) -> io::Result<Self> {
        for _ in 0..2 {
            if CompactSize::read(&mut reader)? != 0 {
                return Err(invalid(
                    "a v7 transparent bundle with post-quantum inputs or outputs needs the pq feature",
                ));
            }
        }
        Ok(Self)
    }

    fn input_count(&self) -> usize {
        0
    }

    fn is_empty(&self) -> bool {
        true
    }

    fn effects_digest(&self) -> Blake2bHash {
        empty_pq_effects_digest()
    }
}

/// The PQ effects digest of two zero counts.
fn empty_pq_effects_digest() -> Blake2bHash {
    let mut h = hasher(PQ_EFFECTS_PERSONALIZATION);
    write_empty_pq_effects(&mut h).expect("hashing does not fail");
    h.finalize()
}

/// The PQ auth digest of no PQ inputs.
pub(crate) fn empty_pq_auth_digest() -> Blake2bHash {
    hasher(PQ_AUTH_PERSONALIZATION).finalize()
}

fn write_empty_pq_effects<W: Write>(mut writer: W) -> io::Result<()> {
    CompactSize::write(&mut writer, 0)?;
    CompactSize::write(&mut writer, 0)
}

/// The effecting data of a v7 transparent bundle: each legacy input's previous output
/// and sequence number, the legacy outputs, and the PQ lists.
pub(crate) struct Effects {
    inputs: Vec<TxIn<transparent::EffectsOnly>>,
    outputs: Vec<TxOut>,
    pq: PqEffects,
}

impl Effects {
    /// Reads the effecting data, which must have at least one legacy or PQ input or
    /// output.
    pub(crate) fn read<R: Read>(mut reader: R) -> io::Result<Self> {
        let inputs = Vector::read(&mut reader, |r| {
            let prevout = OutPoint::read(&mut *r)?;
            Ok(TxIn::from_parts(prevout, (), r.read_u32_le()?))
        })?;
        let outputs = Vector::read(&mut reader, TxOut::read)?;
        let pq = PqEffects::read(&mut reader)?;
        if inputs.is_empty() && outputs.is_empty() && pq.is_empty() {
            return Err(invalid("an empty v7 transparent bundle must be omitted"));
        }
        Ok(Self {
            inputs,
            outputs,
            pq,
        })
    }

    /// Returns `true` if the bundle spends at least one legacy or PQ input, and so has
    /// authorizing data.
    pub(crate) fn has_inputs(&self) -> bool {
        !self.inputs.is_empty() || self.pq.input_count() > 0
    }

    /// T.3.0 `transparent_effects_digest`.
    pub(crate) fn effects_digest(&self) -> Blake2bHash {
        effects_digest(
            &txid::transparent_digests(&self.inputs, &self.outputs),
            &self.pq.effects_digest(),
        )
    }

    /// Reads the authorizing data: one `sighashInfo` and `scriptSig` per legacy input,
    /// then one per PQ input, each `sighashInfo` of any variant.
    pub(crate) fn read_auth<R: Read>(&self, mut reader: R) -> io::Result<Auth> {
        let legacy = Array::read(&mut reader, self.inputs.len(), |r| InputAuth::read(r))?;
        #[cfg(feature = "pq")]
        let pq = pq::read_auth(&mut reader, self.pq.input_count())?;
        #[cfg(not(feature = "pq"))]
        let pq = Vec::new();
        Ok(Auth { legacy, pq })
    }

    /// Assembles the typed parts from these effects and the authorizing data, each of
    /// which must use sighash variant 0. A legacy bundle with neither inputs nor outputs
    /// is `None`, as are PQ parts with neither.
    pub(crate) fn into_parts(self, auth: Auth) -> io::Result<Parts> {
        assert_eq!(
            self.inputs.len(),
            auth.legacy.len(),
            "the authorizing data was read with one scriptSig per legacy input"
        );
        #[cfg(feature = "pq")]
        let pq = self.pq.into_parts(auth.pq)?;
        let vin = self
            .inputs
            .into_iter()
            .zip(auth.legacy)
            .map(|(input, auth)| {
                let (sighash_info, script_sig) = auth.into_parts();
                sighash_info.require_v0()?;
                Ok(TxIn::from_parts(
                    input.prevout().clone(),
                    script_sig,
                    input.sequence(),
                ))
            })
            .collect::<io::Result<Vec<_>>>()?;
        let bundle = transparent::Bundle {
            vin,
            vout: self.outputs,
            authorization: transparent::Authorized,
        };
        Ok(Parts {
            bundle: has_legacy_effects(&bundle).then_some(bundle),
            #[cfg(feature = "pq")]
            pq,
        })
    }
}

/// The typed parts that a transparent payload decodes into.
pub(crate) struct Parts {
    /// The legacy inputs and outputs, if there are any.
    pub(crate) bundle: Option<transparent::Bundle<transparent::Authorized>>,
    /// The PQ inputs and outputs, if there are any.
    #[cfg(feature = "pq")]
    pub(crate) pq: Option<PqParts<transparent::Authorized>>,
}

/// The authorizing data of a v7 transparent bundle: that of each legacy input, then that
/// of each PQ input.
pub(crate) struct Auth {
    legacy: Vec<InputAuth>,
    pq: Vec<InputAuth>,
}

/// The authorizing data of one v7 transparent input, legacy or PQ:
/// `TransparentInputAuth`.
pub(crate) struct InputAuth {
    sighash_info: SighashInfo,
    script_sig: Script,
}

impl InputAuth {
    pub(crate) fn read<R: Read>(mut reader: R) -> io::Result<Self> {
        Ok(Self {
            sighash_info: SighashInfo::read(&mut reader)?,
            script_sig: Script::read(reader)?,
        })
    }

    /// The field encoding of the `sighashInfo`, and the `scriptSig`.
    pub(crate) fn fields(&self) -> (&[u8], &Script) {
        (self.sighash_info.field_encoding(), &self.script_sig)
    }

    pub(crate) fn into_parts(self) -> (SighashInfo, Script) {
        (self.sighash_info, self.script_sig)
    }
}

/// A.1.0 `transparent_auth_digest`, over the authorizing data of each input.
pub(crate) fn auth_digest(auth: &Auth) -> Blake2bHash {
    #[cfg(feature = "pq")]
    let pq_auth_digest = pq::auth_digest(&auth.pq);
    #[cfg(not(feature = "pq"))]
    let pq_auth_digest = {
        debug_assert!(auth.pq.is_empty());
        empty_pq_auth_digest()
    };
    finish_auth_digest(
        legacy_auth_state(auth.legacy.iter().map(InputAuth::fields)),
        &pq_auth_digest,
    )
}

/// T.3.0 `transparent_effects_digest`, from the legacy inputs' and outputs' digests and
/// the PQ effects digest.
fn effects_digest(
    legacy: &TransparentDigests<Blake2bHash>,
    pq_effects_digest: &Blake2bHash,
) -> Blake2bHash {
    let mut h = hasher(ZCASH_TRANSPARENT_HASH_PERSONALIZATION);
    h.write_all(legacy.prevouts_digest.as_bytes()).unwrap();
    h.write_all(legacy.sequence_digest.as_bytes()).unwrap();
    h.write_all(legacy.outputs_digest.as_bytes()).unwrap();
    h.write_all(pq_effects_digest.as_bytes()).unwrap();
    h.finalize()
}

/// T.3.0 `transparent_effects_digest` of a typed v7 transaction, whose legacy digests
/// are `legacy` (`None` without legacy inputs or outputs) and whose PQ effects digest is
/// `pq_effects_digest` (`None` without PQ inputs or outputs). Returns `None` if the
/// bundle has no effects, and so no entry.
pub(crate) fn typed_effects_digest(
    legacy: Option<&TransparentDigests<Blake2bHash>>,
    pq_effects_digest: Option<&Blake2bHash>,
) -> Option<Blake2bHash> {
    if legacy.is_none() && pq_effects_digest.is_none() {
        return None;
    }
    let pq_effects_digest = pq_effects_digest
        .copied()
        .unwrap_or_else(empty_pq_effects_digest);
    Some(match legacy {
        Some(legacy) => effects_digest(legacy, &pq_effects_digest),
        None => effects_digest(
            &txid::transparent_digests::<transparent::EffectsOnly>(&[], &[]),
            &pq_effects_digest,
        ),
    })
}

/// The hash state of `transparent_auth_digest` after the legacy inputs' authorizing
/// fields, which [`finish_auth_digest`] completes with the PQ auth digest.
pub(crate) fn legacy_auth_state<'a>(
    inputs: impl IntoIterator<Item = (&'a [u8], &'a Script)>,
) -> State {
    let mut h = hasher(ZCASH_TRANSPARENT_SCRIPTS_HASH_PERSONALIZATION);
    for (sighash_info, script_sig) in inputs {
        h.write_all(sighash_info).unwrap();
        script_sig.write(&mut h).unwrap();
    }
    h.0
}

/// A.1.0 `transparent_auth_digest`: completes [`legacy_auth_state`] with the PQ auth
/// digest.
pub(crate) fn finish_auth_digest(legacy: State, pq_auth_digest: &Blake2bHash) -> Blake2bHash {
    let mut h = StateWrite(legacy);
    h.write_all(pq_auth_digest.as_bytes()).unwrap();
    h.finalize()
}

/// Writes the effecting data of a v7 transaction's transparent bundle.
pub(crate) fn write_effects<W: Write, A: Authorization>(
    mut writer: W,
    tx: &TransactionData<A>,
) -> io::Result<()> {
    match &tx.transparent_bundle {
        Some(bundle) => {
            CompactSize::write(&mut writer, bundle.vin.len())?;
            for txin in &bundle.vin {
                txin.prevout().write(&mut writer)?;
                writer.write_u32_le(txin.sequence())?;
            }
            Vector::write(&mut writer, &bundle.vout, |w, out| out.write(w))?;
        }
        None => {
            CompactSize::write(&mut writer, 0)?;
            CompactSize::write(&mut writer, 0)?;
        }
    }
    #[cfg(feature = "pq")]
    return pq::write_effects(writer, tx.pq.as_ref());
    #[cfg(not(feature = "pq"))]
    write_empty_pq_effects(writer)
}

/// Writes the authorizing data of a v7 transaction's transparent bundle.
pub(crate) fn write_auth<W: Write>(
    mut writer: W,
    tx: &TransactionData<Authorized>,
) -> io::Result<()> {
    for txin in tx.transparent_bundle.iter().flat_map(|b| &b.vin) {
        sighash_info::write_v0(&mut writer)?;
        txin.script_sig().write(&mut writer)?;
    }
    #[cfg(feature = "pq")]
    pq::write_auth(&mut writer, tx.pq.as_ref())?;
    Ok(())
}

fn invalid(message: &'static str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, message)
}
