//! The post-quantum inputs and outputs of the v7 transparent bundle (ZIP 248 bundle type
//! 0, variant 0).
//!
//! A post-quantum (PQ) output is not a script. It is a value, an output format, a
//! signature scheme within that format, and a 32-byte commitment to the script that a
//! spend must reveal and satisfy. Because it is never a legacy script, a node that does
//! not know the PQ rules cannot treat it as anyone-can-spend. PQ entries parse wherever v7
//! does, so a node that enables PQ spends later than v7 has to reject them itself until
//! then.
//!
//! # Encoding
//!
//! The transparent bundle's effecting data is its legacy inputs and outputs followed by
//! two more lists, and its authorizing data the legacy inputs' authorization followed by
//! the PQ inputs'; see [`super::transparent`]. This module holds the PQ lists:
//!
//! - effecting data: a `compactSize` PQ input count, then per input its previous output
//!   (32-byte txid and 4-byte little-endian index) and its 4-byte little-endian
//!   `nSequence`; then a `compactSize` PQ output count, then per output its 8-byte
//!   little-endian value, its format byte, its scheme byte and its 32-byte commitment.
//! - authorizing data: per PQ input, in order, a `sighashInfo` and a
//!   `compactSize`-prefixed `scriptSig`: the spend's arguments followed by the committed
//!   script, as [`PqOutput::verify_spend`] consumes them. No count precedes them, since
//!   the effecting data fixes it.
//! - value: PQ coins are transparent value. The transparent bundle's one
//!   `mValuePoolDeltas` entry is the value of every coin its legacy and PQ inputs spend,
//!   less the value of every legacy and PQ output it creates.
//!
//! The PQ effects digest is the BLAKE2b-256 hash, personalized with `ZTxIdPqTrnspHash`,
//! of the PQ lists' effecting encoding (from the PQ input count to the last PQ output),
//! and the PQ auth digest the BLAKE2b-256 hash, personalized with `ZTxAuthPqTrnHash`, of
//! the PQ inputs' authorizing encoding. The transparent effects digest takes the PQ
//! effects digest just before the lock time, and the transparent auth digest ends with the
//! PQ auth digest.
//!
//! # One set of unspent outputs
//!
//! PQ outputs share the transparent outpoint space: PQ output `j` of a transaction with
//! identifier `T` is the outpoint `(T, n + j)`, where `n` is the number of legacy outputs
//! of the transaction's transparent bundle (zero without any). See [`pq_output_index`].
//! A legacy transparent input may spend only a legacy output, and a PQ input only a PQ
//! output; the node enforces this from the kind of coin it stores with each unspent
//! output, since one transaction cannot tell.
//!
//! [`PqOutput::verify_spend`]: ::transparent::pq::output::PqOutput::verify_spend

use alloc::vec::Vec;
use corez::io::{self, Read, Write};

use blake2b_simd::Hash as Blake2bHash;

use ::transparent::{
    bundle::{self as transparent, OutPoint},
    pq::{ParameterSet, output::PqOutput},
};
use zcash_protocol::{
    TxId,
    encoding::{Array, CompactSize, Vector},
    value::Zatoshis,
};

use super::{
    digest::hasher,
    sighash_info,
    transparent::{InputAuth, PQ_AUTH_PERSONALIZATION, PQ_EFFECTS_PERSONALIZATION},
};
use crate::encoding::{ReadBytesExt, WriteBytesExt};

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
/// whose transparent bundle has `legacy_output_count` legacy outputs.
///
/// Returns `None` if the index does not fit in an outpoint's 32 bits, which no
/// transaction that fits in a block reaches.
pub fn pq_output_index(legacy_output_count: usize, j: usize) -> Option<u32> {
    legacy_output_count
        .checked_add(j)
        .and_then(|index| u32::try_from(index).ok())
}

/// The outpoint of PQ output `j` of the transaction `txid`, whose transparent bundle has
/// `legacy_output_count` legacy outputs. See [`pq_output_index`].
pub fn pq_outpoint(txid: TxId, legacy_output_count: usize, j: usize) -> Option<OutPoint> {
    pq_output_index(legacy_output_count, j).map(|index| OutPoint::new(*txid.as_ref(), index))
}

/// Experimental Regtest sighash variant, followed by the first PQ index as a little-endian u16.
pub(crate) const GROUP_VARIANT: u8 = 1;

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
    group: Option<[u8; 4]>,
}

impl<A: transparent::Authorization> Clone for PqTxIn<A> {
    fn clone(&self) -> Self {
        Self {
            prevout: self.prevout.clone(),
            sequence: self.sequence,
            script_sig: self.script_sig.clone(),
            group: self.group,
        }
    }
}

impl<A: transparent::Authorization> PartialEq for PqTxIn<A> {
    fn eq(&self, other: &Self) -> bool {
        self.prevout == other.prevout
            && self.sequence == other.sequence
            && self.script_sig == other.script_sig
            && self.group == other.group
    }
}

impl<A: transparent::Authorization> PqTxIn<A> {
    /// Constructs a PQ input.
    pub fn from_parts(prevout: OutPoint, script_sig: A::ScriptSig, sequence: u32) -> Self {
        Self {
            prevout,
            sequence,
            script_sig,
            group: None,
        }
    }

    /// Selects experimental grouped authorization. The first input points to itself.
    pub(crate) fn with_group(mut self, first: Option<u16>) -> Self {
        self.group = first.map(|index| {
            let [lo, hi] = index.to_le_bytes();
            [3, GROUP_VARIANT, lo, hi]
        });
        self
    }

    /// First PQ input of this authorization, or None for an individual spend.
    pub fn group_first(&self) -> Option<u16> {
        self.group
            .map(|[_, _, lo, hi]| u16::from_le_bytes([lo, hi]))
    }

    fn sighash_info(&self) -> &[u8] {
        match &self.group {
            Some(bytes) => bytes,
            None => &sighash_info::SIGHASH_INFO_V0,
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

/// The post-quantum inputs and outputs of a v7 transaction's transparent bundle.
///
/// The `scriptSig` of each input takes the transparent bundle's authorization state, so a
/// transaction's legacy and PQ inputs are authorized together.
#[derive(Debug)]
pub struct PqParts<A: transparent::Authorization> {
    inputs: Vec<PqTxIn<A>>,
    outputs: Vec<PqTxOut>,
}

impl<A: transparent::Authorization> Clone for PqParts<A> {
    fn clone(&self) -> Self {
        Self {
            inputs: self.inputs.clone(),
            outputs: self.outputs.clone(),
        }
    }
}

impl<A: transparent::Authorization> PartialEq for PqParts<A> {
    fn eq(&self, other: &Self) -> bool {
        self.inputs == other.inputs && self.outputs == other.outputs
    }
}

impl<A: transparent::Authorization> PqParts<A> {
    /// Constructs the PQ inputs and outputs. A v7 transaction drops them when there are
    /// neither inputs nor outputs, since the encoding then holds two zero counts.
    pub fn from_parts(inputs: Vec<PqTxIn<A>>, outputs: Vec<PqTxOut>) -> Self {
        Self { inputs, outputs }
    }

    /// The PQ inputs.
    pub fn inputs(&self) -> &[PqTxIn<A>] {
        &self.inputs
    }

    /// The PQ inputs, to change in tests.
    #[cfg(test)]
    pub(crate) fn inputs_mut(&mut self) -> &mut Vec<PqTxIn<A>> {
        &mut self.inputs
    }

    /// The PQ outputs.
    pub fn outputs(&self) -> &[PqTxOut] {
        &self.outputs
    }

    /// Returns `true` if there are neither inputs nor outputs.
    pub fn is_empty(&self) -> bool {
        self.inputs.is_empty() && self.outputs.is_empty()
    }

    /// Maps each input's `scriptSig` to another authorization state.
    pub fn map_script_sigs<B: transparent::Authorization>(
        self,
        mut f: impl FnMut(A::ScriptSig) -> B::ScriptSig,
    ) -> PqParts<B> {
        PqParts {
            inputs: self
                .inputs
                .into_iter()
                .map(|input| PqTxIn {
                    prevout: input.prevout,
                    sequence: input.sequence,
                    script_sig: f(input.script_sig),
                    group: input.group,
                })
                .collect(),
            outputs: self.outputs,
        }
    }
}

/// The PQ lists of a transparent bundle's effecting data, as decoded from a payload:
/// each input's previous output and sequence number, and the outputs.
pub(crate) struct Effects {
    inputs: Vec<(OutPoint, u32)>,
    outputs: Vec<PqTxOut>,
}

impl Effects {
    /// Reads the PQ lists, which may both be empty.
    pub(crate) fn read<R: Read>(mut reader: R) -> io::Result<Self> {
        let inputs = Vector::read(&mut reader, |r| {
            let prevout = OutPoint::read(&mut *r)?;
            Ok((prevout, r.read_u32_le()?))
        })?;
        let outputs = Vector::read(&mut reader, |r| PqTxOut::read(r))?;
        Ok(Self { inputs, outputs })
    }

    /// The number of PQ inputs, each of which has authorizing data.
    pub(crate) fn input_count(&self) -> usize {
        self.inputs.len()
    }

    /// Returns `true` if there are neither PQ inputs nor PQ outputs.
    pub(crate) fn is_empty(&self) -> bool {
        self.inputs.is_empty() && self.outputs.is_empty()
    }

    /// The PQ effects digest.
    pub(crate) fn effects_digest(&self) -> Blake2bHash {
        effects_digest_of(
            self.inputs
                .iter()
                .map(|(prevout, sequence)| (prevout, *sequence)),
            &self.outputs,
        )
    }

    /// Assembles the PQ parts from these effects and the authorizing data of each PQ
    /// input, checking group pointers before returning. Returns `None` if there are neither
    /// inputs nor outputs.
    pub(crate) fn into_parts(
        self,
        auth: Vec<InputAuth>,
    ) -> io::Result<Option<PqParts<transparent::Authorized>>> {
        assert_eq!(
            self.inputs.len(),
            auth.len(),
            "the authorizing data was read with one scriptSig per PQ input"
        );
        if self.is_empty() {
            return Ok(None);
        }
        let inputs: Vec<PqTxIn<transparent::Authorized>> = self
            .inputs
            .into_iter()
            .zip(auth)
            .map(|((prevout, sequence), auth)| {
                let (sighash_info, script_sig) = auth.into_parts();
                let first = match sighash_info.field_encoding() {
                    [3, GROUP_VARIANT, lo, hi] => Some(u16::from_le_bytes([*lo, *hi])),
                    _ => {
                        sighash_info.require_v0()?;
                        None
                    }
                };
                Ok(PqTxIn::from_parts(prevout, script_sig, sequence).with_group(first))
            })
            .collect::<io::Result<Vec<_>>>()?;
        crate::transaction::pq::validate_group_layout(inputs.iter().map(|input| {
            (
                input.group_first(),
                input.sequence(),
                input.script_sig().0.0.is_empty(),
            )
        }))
        .map_err(|_| invalid("invalid PQ authorization group"))?;
        Ok(Some(PqParts {
            inputs,
            outputs: self.outputs,
        }))
    }
}

/// Reads the authorizing data of `count` PQ inputs.
pub(crate) fn read_auth<R: Read>(reader: R, count: usize) -> io::Result<Vec<InputAuth>> {
    Array::read(reader, count, |r| InputAuth::read(r))
}

/// The PQ auth digest, from the authorizing data of each PQ input.
pub(crate) fn auth_digest(auth: &[InputAuth]) -> Blake2bHash {
    auth_digest_of(auth.iter().map(InputAuth::fields))
}

/// The PQ effects digest of typed PQ parts; with none, that of two zero counts.
pub(crate) fn parts_effects_digest<A: transparent::Authorization>(
    parts: Option<&PqParts<A>>,
) -> Blake2bHash {
    match parts {
        Some(parts) => effects_digest_of(
            parts
                .inputs
                .iter()
                .map(|input| (&input.prevout, input.sequence)),
            &parts.outputs,
        ),
        None => effects_digest_of(core::iter::empty(), &[]),
    }
}

/// The PQ auth digest of typed, authorized PQ parts; with none, that of no inputs.
pub(crate) fn parts_auth_digest(parts: Option<&PqParts<transparent::Authorized>>) -> Blake2bHash {
    auth_digest_of(parts.into_iter().flat_map(|parts| {
        parts
            .inputs
            .iter()
            .map(|input| (input.sighash_info(), &input.script_sig))
    }))
}

fn effects_digest_of<'a>(
    inputs: impl ExactSizeIterator<Item = (&'a OutPoint, u32)>,
    outputs: &[PqTxOut],
) -> Blake2bHash {
    let mut h = hasher(PQ_EFFECTS_PERSONALIZATION);
    write_effects_parts(&mut h, inputs, outputs).expect("hashing does not fail");
    h.finalize()
}

fn auth_digest_of<'a>(
    inputs: impl Iterator<Item = (&'a [u8], &'a ::transparent::address::Script)>,
) -> Blake2bHash {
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

/// Writes the PQ lists of the effecting data; with no PQ parts, two zero counts.
pub(crate) fn write_effects<W: Write, A: transparent::Authorization>(
    writer: W,
    parts: Option<&PqParts<A>>,
) -> io::Result<()> {
    match parts {
        Some(parts) => write_effects_parts(
            writer,
            parts
                .inputs
                .iter()
                .map(|input| (&input.prevout, input.sequence)),
            &parts.outputs,
        ),
        None => write_effects_parts(writer, core::iter::empty(), &[]),
    }
}

/// Writes the authorizing data of the PQ inputs.
pub(crate) fn write_auth<W: Write>(
    mut writer: W,
    parts: Option<&PqParts<transparent::Authorized>>,
) -> io::Result<()> {
    for input in parts.into_iter().flat_map(|parts| &parts.inputs) {
        writer.write_all(input.sighash_info())?;
        input.script_sig.write(&mut writer)?;
    }
    Ok(())
}

fn invalid(message: &'static str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, message)
}
