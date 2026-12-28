//! Orchard spends can accompany an Ironwood key switch. They share its authorization.
use super::{
    OrchardBundle,
    ironwood_joinsplit::Error,
    pq_shielded::encoding::{
        array, distinct, hash, invalid, read_balance, read_nullifier, read_proofs, total,
        write_proofs,
    },
};
use crate::transaction::TransactionData;
use alloc::vec::Vec;
use blake2b_simd::Hash as Blake2bHash;
use corez::io::{self, Write};
#[cfg(feature = "pq-shielded-transaction")]
use orchard::circuit::KeySwitchOrchardWitness;
use orchard::{Proof, note::Nullifier};
use zcash_protocol::{
    encoding::{CompactSize, Vector},
    value::{ZatBalance, Zatoshis},
};

/// How many notes one proof for old Orchard notes spends.
const ORCHARD_INPUTS: usize = 10;
/// What a proof for notes of the closed Orchard pool spends.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OrchardSpend {
    /// The nullifier of each input, or the value that an unused input reveals in its place.
    pub nullifiers: [Nullifier; ORCHARD_INPUTS],
    /// The value that leaves the pool.
    pub value_balance: Zatoshis,
}

/// The Orchard bundle of a key switch that spends Orchard notes. Its proofs are unverified,
/// and authorize nothing without those of the [`IronwoodJoinSplits`](super::ironwood_joinsplit::IronwoodJoinSplits).
#[derive(Clone, Debug)]
pub struct OrchardKeySwitch {
    spends: Vec<OrchardSpend>,
    pub(in crate::transaction) balance: ZatBalance,
    anchor: [u8; 32],
    proofs: Vec<Proof>,
}

#[cfg(feature = "pq-shielded-transaction")]
impl OrchardSpend {
    /// What the proof of `witness` spends.
    pub fn new(witness: &KeySwitchOrchardWitness) -> Result<Self, Error> {
        Ok(Self {
            nullifiers: witness.nullifiers(),
            value_balance: Zatoshis::from_nonnegative_i64(witness.value_balance())
                .map_err(|_| Error::Balance)?,
        })
    }
}
impl OrchardSpend {
    /// Writes its encoding.
    fn write(&self, mut writer: impl Write) -> io::Result<()> {
        for nullifier in &self.nullifiers {
            writer.write_all(&nullifier.to_bytes())?;
        }
        writer.write_all(&self.value_balance.to_i64_le_bytes())
    }

    /// Reads what [`Self::write`] writes.
    fn read(reader: &mut &[u8]) -> io::Result<Self> {
        let nullifiers = (0..ORCHARD_INPUTS)
            .map(|_| read_nullifier(reader))
            .collect::<io::Result<Vec<_>>>()?;
        Ok(Self {
            nullifiers: (nullifiers.try_into()).expect("it has the length of the range"),
            value_balance: Zatoshis::try_from(read_balance(reader)?)
                .map_err(|_| invalid("Orchard value balance"))?,
        })
    }
}

impl OrchardKeySwitch {
    pub(super) fn heap_bytes(&self) -> usize {
        use super::pq_shielded::{proof_bytes, vec_bytes};
        vec_bytes(&self.spends) + proof_bytes(&self.proofs)
    }

    /// Checks the bundle's effects.
    pub(super) fn new(spends: Vec<OrchardSpend>) -> Result<Self, Error> {
        // The bundle is left out if there are none.
        if spends.is_empty() {
            return Err(Error::Bundles);
        }
        if !distinct(spends.iter().flat_map(|spend| &spend.nullifiers)) {
            return Err(Error::DuplicateNullifier);
        }
        Ok(Self {
            balance: total(spends.iter().map(|spend| spend.value_balance.into()))?,
            spends,
            anchor: [0; 32],
            proofs: Vec::new(),
        })
    }

    /// The Orchard notes that the key switch spends.
    pub fn spends(&self) -> &[OrchardSpend] {
        &self.spends
    }

    /// The final root of the Orchard recovery tree.
    pub fn anchor(&self) -> [u8; 32] {
        self.anchor
    }

    #[cfg(feature = "pq-shielded-verification")]
    pub(super) fn proofs(&self) -> &[Proof] {
        &self.proofs
    }

    /// Attaches the proofs, if none is missing or empty.
    pub(super) fn authorize(&mut self, anchor: [u8; 32], proofs: Vec<Proof>) -> Result<(), Error> {
        if proofs.len() != self.spends.len() || proofs.iter().any(|proof| proof.as_ref().is_empty())
        {
            return Err(Error::Proofs);
        }
        self.anchor = anchor;
        self.proofs = proofs;
        Ok(())
    }

    /// Reads the bundle without its proofs.
    pub(super) fn read_effects(reader: &mut &[u8]) -> io::Result<Self> {
        let mut spends = Vector::read(reader, |r| OrchardSpend::read(r))?;
        spends.shrink_to_fit();
        Ok(Self::new(spends)?)
    }

    /// Writes what [`Self::read_effects`] reads.
    pub(super) fn write_effects(&self, mut writer: impl Write) -> io::Result<()> {
        CompactSize::write(&mut writer, self.spends.len())?;
        self.write_spends(writer)
    }

    /// Writes the spends without their number.
    fn write_spends(&self, mut writer: impl Write) -> io::Result<()> {
        (self.spends.iter()).try_for_each(|spend| spend.write(&mut writer))
    }

    /// Reads the proofs that these effects need.
    pub(super) fn read_auth(&mut self, reader: &mut &[u8]) -> io::Result<()> {
        let anchor = array(reader)?;
        let proofs = read_proofs(reader, self.spends.len())?;
        Ok(self.authorize(anchor, proofs)?)
    }

    /// Writes what [`Self::read_auth`] reads.
    pub(super) fn write_auth(&self, writer: impl Write) -> io::Result<()> {
        write_proofs(writer, &self.anchor, self.proofs.iter().map(AsRef::as_ref))
    }

    /// The bundle's digest in the transaction identifier.
    pub fn effects_digest(&self) -> Blake2bHash {
        hash(b"ZTxIdOrchRecHash", |writer| self.write_spends(writer))
    }

    /// The bundle's digest in the commitment to authorizing data.
    pub fn auth_digest(&self) -> Blake2bHash {
        hash(b"ZTxAuthOrchRecHs", |writer| self.write_auth(writer))
    }
}

impl<A: crate::transaction::Authorization> TransactionData<A> {
    /// The Orchard notes that a key switch spends, if any.
    pub fn orchard_key_switch(&self) -> Option<&OrchardKeySwitch> {
        match &self.orchard_bundle {
            Some(OrchardBundle::KeySwitch(bundle)) => Some(bundle),
            _ => None,
        }
    }
}
