//! The post-quantum transparent bundle: ZIP 248 bundle type 7, variant 0.
//!
//! A post-quantum (PQ) output is not a script. It is a value, an output format, a
//! signature scheme within that format, and a 32-byte commitment to the script that a
//! spend must reveal and satisfy. Because it is never a legacy script, a node that does
//! not know the PQ rules cannot treat it as anyone-can-spend: without the `pq` feature
//! bundle type 7 is unregistered, and every parser rejects a transaction that carries
//! it.
//!
//! # Encoding
//!
//! The encoding mirrors the v7 transparent bundle's:
//!
//! - effecting data: a `compactSize` input count, then per input its previous output
//!   (32-byte txid and 4-byte little-endian index) and its 4-byte little-endian
//!   `nSequence`; then a `compactSize` output count, then per output its 8-byte
//!   little-endian value, its format byte, its scheme byte and its 32-byte commitment.
//!   A bundle with neither inputs nor outputs is omitted, and decoding rejects one.
//! - authorizing data, present exactly when the bundle has inputs: per input, in order,
//!   a `sighashInfo` and a `compactSize`-prefixed `scriptSig` (the spend's arguments
//!   followed by the committed script, as [`PqOutput::verify_spend`] consumes them). No
//!   count precedes them: the effecting data fixes it.
//! - value: the bundle has its own `mValuePoolDeltas` entry, the value of the PQ outputs
//!   it spends less the value of those it creates. There is no separate chain value pool:
//!   PQ coins are transparent value.
//!
//! The `bundle_effects_digest` is the BLAKE2b-256 hash, personalized with
//! `ZTxIdPqTrnspHash`, of the effecting data's encoding, and the `bundle_auth_digest` the
//! BLAKE2b-256 hash, personalized with `ZTxAuthPqTrnHash`, of the authorizing data's
//! encoding.
//!
//! # One set of unspent outputs
//!
//! PQ outputs share the transparent outpoint space: output `j` of this bundle in a
//! transaction with identifier `T` is the outpoint `(T, n + j)`, where `n` is the number
//! of outputs of the transaction's transparent bundle (zero without one). See
//! [`pq_output_index`]. A legacy transparent input may spend only a legacy output, and a
//! PQ input only a PQ output; the node enforces this from the kind of coin it stores with
//! each unspent output, since one transaction cannot tell.

use alloc::vec::Vec;
use corez::io::{self, Read, Write};

use blake2b_simd::Hash as Blake2bHash;

use ::transparent::{
    address::Script,
    bundle::{self as transparent, OutPoint},
    pq::{ParameterSet, output::PqOutput},
};
use zcash_protocol::{
    TxId,
    encoding::{Array, CompactSize, Vector},
    value::{ZatBalance, Zatoshis},
};

use super::{
    digest::hasher,
    sighash_info::{self, SighashInfo},
};
use crate::encoding::{ReadBytesExt, WriteBytesExt};

/// `bundle_effects_digest` of the PQ transparent bundle.
const PQ_EFFECTS_PERSONALIZATION: &[u8; 16] = b"ZTxIdPqTrnspHash";
/// `bundle_auth_digest` of the PQ transparent bundle.
const PQ_AUTH_PERSONALIZATION: &[u8; 16] = b"ZTxAuthPqTrnHash";

/// The only output format defined so far, in which the commitment is the SHA-256 hash of
/// the committed script.
pub const PQ_FORMAT_0: u8 = 0;

/// Returns the parameter set that an output's format and scheme bytes select, or `None`
/// if no rules define the pair. An output with an undefined pair does not decode.
pub fn pq_parameters(format: u8, scheme: u8) -> Option<ParameterSet> {
    match format {
        PQ_FORMAT_0 => ParameterSet::from_scheme(scheme),
        _ => None,
    }
}

/// The index within its transaction's outpoint space of PQ output `j`, in a transaction
/// whose transparent bundle has `transparent_output_count` outputs.
///
/// Returns `None` if the index does not fit in an outpoint's 32 bits, which no
/// transaction that fits in a block reaches.
pub fn pq_output_index(transparent_output_count: usize, j: usize) -> Option<u32> {
    transparent_output_count
        .checked_add(j)
        .and_then(|index| u32::try_from(index).ok())
}

/// The outpoint of PQ output `j` of the transaction `txid`, whose transparent bundle has
/// `transparent_output_count` outputs. See [`pq_output_index`].
pub fn pq_outpoint(txid: TxId, transparent_output_count: usize, j: usize) -> Option<OutPoint> {
    pq_output_index(transparent_output_count, j).map(|index| OutPoint::new(*txid.as_ref(), index))
}

/// A PQ output: a value locked to the script that `commitment` commits to, under the
/// format and scheme that `parameters` selects.
///
/// This is also what a PQ input's previous output is: a node supplies one for each PQ
/// input it verifies, from its set of unspent outputs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PqTxOut {
    value: Zatoshis,
    parameters: ParameterSet,
    commitment: [u8; 32],
}

/// The previous output of a PQ input, as a node stores it with the unspent output.
pub type PqPreviousOutput = PqTxOut;

impl PqTxOut {
    /// Constructs a PQ output.
    pub fn new(value: Zatoshis, parameters: ParameterSet, commitment: [u8; 32]) -> Self {
        Self {
            value,
            parameters,
            commitment,
        }
    }

    /// The value of the output.
    pub fn value(&self) -> Zatoshis {
        self.value
    }

    /// The parameter set the output's format and scheme select.
    pub fn parameters(&self) -> ParameterSet {
        self.parameters
    }

    /// The output's format byte.
    pub fn format(&self) -> u8 {
        PQ_FORMAT_0
    }

    /// The output's scheme byte, within its format.
    pub fn scheme(&self) -> u8 {
        self.parameters.scheme()
    }

    /// The commitment to the script that a spend must reveal and satisfy.
    pub fn commitment(&self) -> &[u8; 32] {
        &self.commitment
    }

    /// The output as the PQ spend rules check it.
    pub fn pq_output(&self) -> PqOutput {
        PqOutput::new(self.parameters, self.commitment)
    }

    /// Reads an output, rejecting a value above `MAX_MONEY` and an undefined format and
    /// scheme pair.
    pub fn read<R: Read>(mut reader: R) -> io::Result<Self> {
        let value = Zatoshis::from_u64(reader.read_u64_le()?)
            .map_err(|_| invalid("PQ output value is out of range"))?;
        let format = reader.read_u8()?;
        let scheme = reader.read_u8()?;
        let parameters = pq_parameters(format, scheme)
            .ok_or_else(|| invalid("PQ output format and scheme are not defined"))?;
        let mut commitment = [0; 32];
        reader.read_exact(&mut commitment)?;
        Ok(Self {
            value,
            parameters,
            commitment,
        })
    }

    /// Writes the output.
    pub fn write<W: Write>(&self, mut writer: W) -> io::Result<()> {
        writer.write_u64_le(self.value.into_u64())?;
        writer.write_u8(self.format())?;
        writer.write_u8(self.scheme())?;
        writer.write_all(&self.commitment)
    }

    /// The `8 + 1 + 1 + 32` bytes of an encoded output.
    pub const SERIALIZED_SIZE: usize = 42;
}

/// A PQ input: the PQ output it spends, its sequence number, and its `scriptSig` in the
/// form that the authorization state `A` gives it.
#[derive(Debug)]
pub struct PqTxIn<A: transparent::Authorization> {
    prevout: OutPoint,
    sequence: u32,
    script_sig: A::ScriptSig,
}

impl<A: transparent::Authorization> Clone for PqTxIn<A> {
    fn clone(&self) -> Self {
        Self {
            prevout: self.prevout.clone(),
            sequence: self.sequence,
            script_sig: self.script_sig.clone(),
        }
    }
}

impl<A: transparent::Authorization> PartialEq for PqTxIn<A> {
    fn eq(&self, other: &Self) -> bool {
        self.prevout == other.prevout
            && self.sequence == other.sequence
            && self.script_sig == other.script_sig
    }
}

impl<A: transparent::Authorization> PqTxIn<A> {
    /// Constructs a PQ input.
    pub fn from_parts(prevout: OutPoint, script_sig: A::ScriptSig, sequence: u32) -> Self {
        Self {
            prevout,
            sequence,
            script_sig,
        }
    }

    /// The PQ output this input spends.
    pub fn prevout(&self) -> &OutPoint {
        &self.prevout
    }

    /// The input's sequence number.
    pub fn sequence(&self) -> u32 {
        self.sequence
    }

    /// The input's `scriptSig`: for an authorized input, the spend's arguments followed by
    /// the committed script.
    pub fn script_sig(&self) -> &A::ScriptSig {
        &self.script_sig
    }
}

/// The PQ transparent bundle of a v7 transaction.
///
/// The `scriptSig` of each input takes the transparent bundle's authorization state, so a
/// transaction's transparent and PQ inputs are authorized together.
#[derive(Debug)]
pub struct PqBundle<A: transparent::Authorization> {
    inputs: Vec<PqTxIn<A>>,
    outputs: Vec<PqTxOut>,
}

impl<A: transparent::Authorization> Clone for PqBundle<A> {
    fn clone(&self) -> Self {
        Self {
            inputs: self.inputs.clone(),
            outputs: self.outputs.clone(),
        }
    }
}

impl<A: transparent::Authorization> PartialEq for PqBundle<A> {
    fn eq(&self, other: &Self) -> bool {
        self.inputs == other.inputs && self.outputs == other.outputs
    }
}

impl<A: transparent::Authorization> PqBundle<A> {
    /// Constructs a bundle. A v7 transaction drops a bundle with neither inputs nor
    /// outputs, since the encoding omits it.
    pub fn from_parts(inputs: Vec<PqTxIn<A>>, outputs: Vec<PqTxOut>) -> Self {
        Self { inputs, outputs }
    }

    /// The bundle's inputs.
    pub fn inputs(&self) -> &[PqTxIn<A>] {
        &self.inputs
    }

    /// The bundle's inputs, to change in tests.
    #[cfg(test)]
    pub(crate) fn inputs_mut(&mut self) -> &mut Vec<PqTxIn<A>> {
        &mut self.inputs
    }

    /// The bundle's outputs.
    pub fn outputs(&self) -> &[PqTxOut] {
        &self.outputs
    }

    /// Returns `true` if the bundle has neither inputs nor outputs.
    pub fn is_empty(&self) -> bool {
        self.inputs.is_empty() && self.outputs.is_empty()
    }

    /// The bundle's value balance, its `mValuePoolDeltas` entry: the value of the outputs
    /// it spends, `spent`, one per input in input order, less the value of its outputs.
    ///
    /// Returns `None` if `spent` does not have one output per input, or a sum overflows.
    pub fn value_balance(&self, spent: &[PqTxOut]) -> Option<ZatBalance> {
        if spent.len() != self.inputs.len() {
            return None;
        }
        let sum = |values: &mut dyn Iterator<Item = Zatoshis>| {
            values.map(ZatBalance::from).sum::<Option<ZatBalance>>()
        };
        sum(&mut spent.iter().map(PqTxOut::value))?
            - sum(&mut self.outputs.iter().map(PqTxOut::value))?
    }

    /// Maps each input's `scriptSig` to another authorization state.
    pub fn map_script_sigs<B: transparent::Authorization>(
        self,
        mut f: impl FnMut(A::ScriptSig) -> B::ScriptSig,
    ) -> PqBundle<B> {
        PqBundle {
            inputs: self
                .inputs
                .into_iter()
                .map(|input| PqTxIn {
                    prevout: input.prevout,
                    sequence: input.sequence,
                    script_sig: f(input.script_sig),
                })
                .collect(),
            outputs: self.outputs,
        }
    }
}

/// Returns `true` if a PQ bundle has authorizing data, and so an entry in
/// `mAuthBundles`: exactly when it spends at least one input.
pub(crate) fn has_auth<A: transparent::Authorization>(bundle: &PqBundle<A>) -> bool {
    !bundle.inputs.is_empty()
}

/// The effecting data of a PQ bundle: each input's previous output and sequence number,
/// and the outputs.
pub(crate) struct Effects {
    inputs: Vec<(OutPoint, u32)>,
    outputs: Vec<PqTxOut>,
}

impl Effects {
    /// Reads the effecting data, which must have at least one input or output.
    pub(crate) fn read<R: Read>(mut reader: R) -> io::Result<Self> {
        let inputs = Vector::read(&mut reader, |r| {
            let prevout = OutPoint::read(&mut *r)?;
            Ok((prevout, r.read_u32_le()?))
        })?;
        let outputs = Vector::read(&mut reader, |r| PqTxOut::read(r))?;
        if inputs.is_empty() && outputs.is_empty() {
            return Err(invalid("an empty v7 PQ bundle must be omitted"));
        }
        Ok(Self { inputs, outputs })
    }

    /// Returns `true` if the bundle spends at least one input, and so has authorizing
    /// data.
    pub(crate) fn has_inputs(&self) -> bool {
        !self.inputs.is_empty()
    }

    /// The bundle's `bundle_effects_digest`.
    pub(crate) fn effects_digest(&self) -> Blake2bHash {
        effects_digest_of(
            self.inputs
                .iter()
                .map(|(prevout, sequence)| (prevout, *sequence)),
            &self.outputs,
        )
    }

    /// Reads the authorizing data: one `sighashInfo` and `scriptSig` per input.
    pub(crate) fn read_auth<R: Read>(&self, mut reader: R) -> io::Result<Vec<InputAuth>> {
        Array::read(&mut reader, self.inputs.len(), |r| {
            Ok(InputAuth {
                sighash_info: SighashInfo::read(&mut *r)?,
                script_sig: Script::read(r)?,
            })
        })
    }

    /// Assembles the bundle from these effects and the authorizing data of each input,
    /// which must use sighash variant 0.
    pub(crate) fn into_bundle(
        self,
        auth: Vec<InputAuth>,
    ) -> io::Result<PqBundle<transparent::Authorized>> {
        assert_eq!(
            self.inputs.len(),
            auth.len(),
            "the authorizing data was read with one scriptSig per input"
        );
        let inputs = self
            .inputs
            .into_iter()
            .zip(auth)
            .map(|((prevout, sequence), auth)| {
                auth.sighash_info.require_v0()?;
                Ok(PqTxIn::from_parts(prevout, auth.script_sig, sequence))
            })
            .collect::<io::Result<_>>()?;
        Ok(PqBundle {
            inputs,
            outputs: self.outputs,
        })
    }
}

/// The authorizing data of one PQ input.
pub(crate) struct InputAuth {
    sighash_info: SighashInfo,
    script_sig: Script,
}

/// The `bundle_auth_digest` of a PQ bundle, from the authorizing data of each input.
pub(crate) fn auth_digest(auth: &[InputAuth]) -> Blake2bHash {
    auth_digest_of(
        auth.iter()
            .map(|input| (input.sighash_info.field_encoding(), &input.script_sig)),
    )
}

/// The `bundle_effects_digest` of a typed PQ bundle.
pub(crate) fn bundle_effects_digest<A: transparent::Authorization>(
    bundle: &PqBundle<A>,
) -> Blake2bHash {
    effects_digest_of(
        bundle
            .inputs
            .iter()
            .map(|input| (&input.prevout, input.sequence)),
        &bundle.outputs,
    )
}

/// The `bundle_auth_digest` of a typed, authorized PQ bundle with inputs.
pub(crate) fn bundle_auth_digest(bundle: &PqBundle<transparent::Authorized>) -> Blake2bHash {
    auth_digest_of(
        bundle
            .inputs
            .iter()
            .map(|input| (&sighash_info::SIGHASH_INFO_V0[..], &input.script_sig)),
    )
}

fn effects_digest_of<'a>(
    inputs: impl ExactSizeIterator<Item = (&'a OutPoint, u32)>,
    outputs: &[PqTxOut],
) -> Blake2bHash {
    let mut h = hasher(PQ_EFFECTS_PERSONALIZATION);
    write_effects_parts(&mut h, inputs, outputs).expect("hashing does not fail");
    h.finalize()
}

fn auth_digest_of<'a>(inputs: impl Iterator<Item = (&'a [u8], &'a Script)>) -> Blake2bHash {
    let mut h = hasher(PQ_AUTH_PERSONALIZATION);
    for (sighash_info, script_sig) in inputs {
        h.write_all(sighash_info).unwrap();
        script_sig.write(&mut h).unwrap();
    }
    h.finalize()
}

fn write_effects_parts<'a, W: Write>(
    mut writer: W,
    inputs: impl ExactSizeIterator<Item = (&'a OutPoint, u32)>,
    outputs: &[PqTxOut],
) -> io::Result<()> {
    CompactSize::write(&mut writer, inputs.len())?;
    for (prevout, sequence) in inputs {
        prevout.write(&mut writer)?;
        writer.write_u32_le(sequence)?;
    }
    Vector::write(&mut writer, outputs, |w, out| out.write(w))
}

/// Writes the effecting data of a PQ bundle.
pub(crate) fn write_effects<W: Write, A: transparent::Authorization>(
    writer: W,
    bundle: &PqBundle<A>,
) -> io::Result<()> {
    write_effects_parts(
        writer,
        bundle
            .inputs
            .iter()
            .map(|input| (&input.prevout, input.sequence)),
        &bundle.outputs,
    )
}

/// Writes the authorizing data of a PQ bundle.
pub(crate) fn write_auth<W: Write>(
    mut writer: W,
    bundle: &PqBundle<transparent::Authorized>,
) -> io::Result<()> {
    for input in &bundle.inputs {
        sighash_info::write_v0(&mut writer)?;
        input.script_sig.write(&mut writer)?;
    }
    Ok(())
}

fn invalid(message: &'static str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, message)
}
