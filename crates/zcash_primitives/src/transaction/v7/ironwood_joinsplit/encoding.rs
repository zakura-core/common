//! The Ironwood JoinSplit wire encoding and the digests over its fields.
use super::super::{
    digest::hasher,
    pq_shielded::encoding::{
        array, hash, invalid, read_balance, read_nullifier, read_proofs, write_proofs,
    },
};
use super::{Error, IronwoodJoinSplits, JoinSplit, JoinSplitShape};
use alloc::vec::Vec;
use blake2b_simd::Hash as Blake2bHash;
use corez::io::{self, Write};
use orchard::{
    bundle::{
        commitments::{hash_ironwood_opaque_payload, hash_opaque_payload_hashes},
        opaque_payloads::{OPAQUE_PAYLOAD_LEN, OpaquePayload},
    },
    note::ExtractedNoteCommitment,
    note_encryption::JoinSplitOutput,
};
use zcash_note_encryption::{COMPACT_NOTE_SIZE, EphemeralKeyBytes};
use zcash_protocol::encoding::{CompactSize, Vector};

/// The length of a memo.
const MEMO_SIZE: usize = 512;
/// The byte that marks a payment. No other values than this and [`KEY_SWITCH_TAG`] are valid,
/// and their bits do not have the meaning of the flags in ZIP 248's bundles.
const PAYMENT_TAG: u8 = 1;
/// The byte that marks a key switch.
const KEY_SWITCH_TAG: u8 = 3;

impl JoinSplit {
    /// Writes its number of inputs and outputs.
    fn write_size(&self, mut writer: impl Write) -> io::Result<()> {
        CompactSize::write(&mut writer, self.nullifiers.len())?;
        CompactSize::write(&mut writer, self.outputs.len())
    }
    /// Writes its encoding.
    fn write(&self, mut writer: impl Write) -> io::Result<()> {
        self.write_size(&mut writer)?;
        for nullifier in &self.nullifiers {
            writer.write_all(&nullifier.to_bytes())?;
        }
        writer.write_all(&self.value_balance.to_i64_le_bytes())?;
        for output in &self.outputs {
            writer.write_all(&output.cmx().to_bytes())?;
            writer.write_all(&output.ephemeral_key().0)?;
            writer.write_all(output.enc_ciphertext())?;
            writer.write_all(output.out_ciphertext())?;
        }
        Ok(())
    }

    /// Reads what [`Self::write`] writes, if it has a size that some transaction can have.
    fn read(reader: &mut &[u8]) -> io::Result<Self> {
        let inputs = CompactSize::read_t(&mut *reader)?;
        let outputs = CompactSize::read_t(&mut *reader)?;
        JoinSplitShape::from_dimensions(inputs, outputs).ok_or(Error::Size)?;
        // The shape check limits both counts to supported dimensions.
        let mut nullifiers = Vec::with_capacity(inputs);
        for _ in 0..inputs {
            nullifiers.push(read_nullifier(reader)?);
        }
        let value_balance = read_balance(reader)?;
        let mut decoded = Vec::with_capacity(outputs);
        for _ in 0..outputs {
            let cmx = ExtractedNoteCommitment::from_bytes(&array(reader)?);
            decoded.push(JoinSplitOutput::from_parts(
                Option::from(cmx).ok_or_else(|| invalid("note commitment"))?,
                EphemeralKeyBytes(array(reader)?),
                array(reader)?,
                array(reader)?,
            ));
        }
        Ok(Self {
            nullifiers,
            value_balance,
            outputs: decoded,
        })
    }
}

impl IronwoodJoinSplits {
    /// Reads the bundle without its proofs.
    pub(in crate::transaction::v7) fn read_effects(reader: &mut &[u8]) -> io::Result<Self> {
        let count: usize = CompactSize::read_t(&mut *reader)?;
        // Never reserve from the untrusted count before reading the entries.
        let mut joinsplits = (0..count)
            .map(|_| JoinSplit::read(reader))
            .collect::<io::Result<Vec<_>>>()?;
        joinsplits.shrink_to_fit();
        let commitment = match array(reader)? {
            [PAYMENT_TAG] => None,
            [KEY_SWITCH_TAG] => Some(array(reader)?),
            _ => return Err(invalid("tag")),
        };
        let (payloads, []) = core::mem::take(reader).as_chunks::<OPAQUE_PAYLOAD_LEN>() else {
            return Err(invalid("payloads"));
        };
        let payloads = (payloads.iter())
            .map(|payload| OpaquePayload::from_bytes(payload.to_vec()).expect("its exact length"))
            .collect();
        Ok(Self::new(joinsplits, commitment, payloads)?)
    }

    /// Writes what [`Self::read_effects`] reads.
    pub(in crate::transaction::v7) fn write_effects(
        &self,
        mut writer: impl Write,
    ) -> io::Result<()> {
        CompactSize::write(&mut writer, self.joinsplits.len())?;
        for joinsplit in &self.joinsplits {
            joinsplit.write(&mut writer)?;
        }
        self.write_tag(&mut writer)?;
        for payload in &self.payloads {
            writer.write_all(payload.as_bytes())?;
        }
        Ok(())
    }

    /// Writes the tag byte, and the key commitment of a key switch.
    fn write_tag(&self, mut writer: impl Write) -> io::Result<()> {
        match &self.commitment {
            None => writer.write_all(&[PAYMENT_TAG]),
            Some(commitment) => {
                writer.write_all(&[KEY_SWITCH_TAG])?;
                writer.write_all(commitment)
            }
        }
    }

    /// Reads the proofs that these effects need.
    pub(in crate::transaction::v7) fn read_auth(&mut self, reader: &mut &[u8]) -> io::Result<()> {
        let anchor = array(reader)?;
        let proofs = read_proofs(reader, self.joinsplits.len())?;
        let authorization = (self.commitment.is_some())
            .then(|| Vector::read_bytes_from_slice(reader))
            .transpose()?;
        Ok(self.authorize(anchor, proofs, authorization)?)
    }

    /// Writes what [`Self::read_auth`] reads.
    pub(in crate::transaction::v7) fn write_auth(&self, writer: impl Write) -> io::Result<()> {
        let proofs = self.proofs.iter().map(AsRef::as_ref);
        write_proofs(
            writer,
            &self.anchor,
            proofs.chain(self.authorization.as_deref()),
        )
    }

    /// The bundle's digest in the transaction identifier. Like that of ZIP 248's Ironwood
    /// bundle, it hashes what a light client scans, the memos and the rest apart. As in the
    /// draft ZIP for opaque payloads, it takes only the hash of each payload, which is all
    /// that a hardware wallet gets.
    pub fn effects_digest(&self) -> Blake2bHash {
        let (mut compact, mut memos, mut rest) = (
            hasher(b"ZTxIdIrnJSplCHsh"),
            hasher(b"ZTxIdIrnJSplMHsh"),
            hasher(b"ZTxIdIrnJSplNHsh"),
        );
        let mut write = || {
            for joinsplit in &self.joinsplits {
                for nullifier in &joinsplit.nullifiers {
                    compact.write_all(&nullifier.to_bytes())?;
                }
                joinsplit.write_size(&mut rest)?;
                rest.write_all(&joinsplit.value_balance.to_i64_le_bytes())?;
                for output in &joinsplit.outputs {
                    let (note, tail) = output.enc_ciphertext().split_at(COMPACT_NOTE_SIZE);
                    let (memo, tag) = tail.split_at(MEMO_SIZE);
                    compact.write_all(&output.cmx().to_bytes())?;
                    compact.write_all(&output.ephemeral_key().0)?;
                    compact.write_all(note)?;
                    memos.write_all(memo)?;
                    rest.write_all(tag)?;
                    rest.write_all(output.out_ciphertext())?;
                }
            }
            io::Result::Ok(())
        };
        write().expect("a hasher takes every write");
        let payloads: Vec<_> = (self.payloads.iter())
            .map(hash_ironwood_opaque_payload)
            .collect();
        let payloads = hash_opaque_payload_hashes(&payloads, payloads.len())
            .expect("every JoinSplit has an output");
        hash(b"ZTxIdIrnJSpl_Hsh", |writer| {
            writer.write_all(compact.finalize().as_bytes())?;
            writer.write_all(memos.finalize().as_bytes())?;
            writer.write_all(rest.finalize().as_bytes())?;
            self.write_tag(&mut *writer)?;
            writer.write_all(payloads.as_bytes())
        })
    }

    /// The bundle's digest in the commitment to authorizing data.
    pub fn auth_digest(&self) -> Blake2bHash {
        hash(b"ZTxAuthIrnJSpl_H", |writer| self.write_auth(writer))
    }
}
