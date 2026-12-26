//! Bind a single recovery statement to the complete v7 effecting data.
use super::{BundleType, Effects, Error, Header, Pair, Transaction};
use crate::transaction::sighash_v7::recovery_digest;
use alloc::{string::String, vec::Vec};
use orchard::{
    circuit::{
        JoinSplitRecoveryKey, JoinSplitRecoveryStatement, JoinSplitRecoveryWitness, RecoveryAnchor,
    },
    keys::OutgoingViewingKey,
    note::{ExtractedNoteCommitment, Nullifier},
    note_encryption::JoinSplitOutput,
};
use rand_core::CryptoRng;
use zcash_protocol::value::Zatoshis;

/// Failure before a recovery transaction is ready to send.
#[derive(Debug)]
pub enum ProvingError {
    /// The notes do not pay the quoted fee.
    FeeMismatch,
    /// An output could not be encrypted as an Ironwood note.
    Encryption,
    /// Malformed standalone transaction.
    Format(Error),
    /// The recovery prover returned an error.
    Proof(String),
}

impl Transaction {
    /// Encrypt the witness's outputs in order, then authorize the exact bytes
    /// that will be sent. The fee must have been reserved before proving.
    pub fn prove<const N: usize>(
        key: &JoinSplitRecoveryKey<N>,
        witness: &JoinSplitRecoveryWitness<N>,
        header: Header,
        fee: Zatoshis,
        ovk: Option<&OutgoingViewingKey>,
        memos: [[u8; 512]; N],
        rng: &mut impl CryptoRng,
    ) -> Result<Self, ProvingError> {
        let statement = witness.statement();
        if Zatoshis::from_nonnegative_i64(statement.value_balance) != Ok(fee) {
            return Err(ProvingError::FeeMismatch);
        }
        let mut pairs = Vec::with_capacity(N);
        for (i, (note, memo)) in witness.outputs().iter().zip(memos).enumerate() {
            let (output, payload) = JoinSplitOutput::encrypt(ovk, *note, memo, &mut *rng)
                .map_err(|_| ProvingError::Encryption)?;
            if output.cmx() != &statement.commitments[i] {
                return Err(ProvingError::Encryption);
            }
            pairs.push(Pair {
                nullifier: statement.nullifiers[i].to_bytes(),
                cmx: output.cmx().to_bytes(),
                epk: output.ephemeral_key().0,
                enc_ciphertext: *output.enc_ciphertext(),
                out_ciphertext: *output.out_ciphertext(),
                payload: payload
                    .as_bytes()
                    .try_into()
                    .map_err(|_| ProvingError::Encryption)?,
            });
        }
        let effects = Effects::new(header, fee, statement.anchor.to_bytes(), &pairs)
            .map_err(ProvingError::Format)?;
        let proof = key
            .prove(witness, &recovery_digest(effects.txid()))
            .map_err(ProvingError::Proof)?;
        effects
            .with_proof(proof.into_bytes())
            .map_err(ProvingError::Format)
    }

    /// Reconstruct the public statement from the wire data. The caller still
    /// checks the network, activation, root eligibility and spent nullifiers.
    pub fn verify<const N: usize>(&self, key: &JoinSplitRecoveryKey<N>) -> bool {
        self.recovery_statement().is_some_and(|statement| {
            key.verify_bytes(&statement, &recovery_digest(self.txid()), self.proof())
        })
    }

    fn recovery_statement<const N: usize>(&self) -> Option<JoinSplitRecoveryStatement<N>> {
        let pairs = self.pairs();
        if pairs.len() != N {
            return None;
        }
        let mut nullifiers = Vec::with_capacity(N);
        let mut commitments = Vec::with_capacity(N);
        for pair in pairs {
            nullifiers.push(Option::<Nullifier>::from(Nullifier::from_bytes(
                &pair.nullifier,
            ))?);
            commitments.push(Option::<ExtractedNoteCommitment>::from(
                ExtractedNoteCommitment::from_bytes(&pair.cmx),
            )?);
        }
        Some(JoinSplitRecoveryStatement {
            anchor: RecoveryAnchor::from_bytes(self.anchor()),
            nullifiers: nullifiers.try_into().ok()?,
            commitments: commitments.try_into().ok()?,
            value_balance: self.envelope().value_pool_delta(BundleType::IRONWOOD),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::transaction::v7::Envelope;
    use orchard::{
        Note,
        circuit::{JoinSplitRecoveryInput, LegacyLeaf, RecoveryTree},
        keys::{Diversifier, FullViewingKey, PreparedIncomingViewingKey, Scope, SpendingKey},
        note::{NoteVersion, RandomSeed, Rho},
        note_encryption::IronwoodDomain,
        value::NoteValue,
    };
    use rand::{SeedableRng, rngs::StdRng};
    use zcash_note_encryption::{EphemeralKeyBytes, try_note_decryption};

    fn round_trip<const N: usize>() {
        let mut rng = StdRng::seed_from_u64(123);
        let sk = SpendingKey::from_bytes([7; 32]).unwrap();
        let sender = FullViewingKey::from(&sk);
        let recipient = FullViewingKey::from(&SpendingKey::from_bytes([8; 32]).unwrap());
        let d = Diversifier::from_bytes([0; 11]);
        let rho = Rho::from_bytes(&[1; 32]).unwrap();
        let note = Note::from_parts(
            sender.address(d, Scope::External),
            NoteValue::from_raw(100_000),
            rho,
            RandomSeed::from_bytes([9; 32], &rho).unwrap(),
            NoteVersion::V3,
        )
        .unwrap();
        let leaf = LegacyLeaf::from(&note);
        let tree = RecoveryTree::build([leaf]).unwrap();
        let inputs = core::array::from_fn(|index| {
            if index == 0 {
                JoinSplitRecoveryInput::new(note, tree.path(0, leaf).unwrap())
            } else {
                JoinSplitRecoveryInput::dummy(&sender, &mut rng)
            }
        });
        let outputs = core::array::from_fn(|i| match i {
            0 => (
                recipient.address(d, Scope::External),
                NoteValue::from_raw(6000),
            ),
            1 => (
                sender.address(d, Scope::Internal),
                NoteValue::from_raw(94_000 - u64::from(super::super::minimum_fee(N).unwrap())),
            ),
            _ => (sender.address(d, Scope::Internal), NoteValue::from_raw(0)),
        });
        let witness =
            JoinSplitRecoveryWitness::<N>::new(sk, tree.anchor(), inputs, outputs, &mut rng)
                .unwrap();
        let key = JoinSplitRecoveryKey::<N>::new().unwrap();
        let header = Header {
            consensus_branch_id: 0x3d9f4c21,
            expiry_height: 200,
        };
        let fee = super::super::minimum_fee(N).unwrap();
        assert!(matches!(
            Transaction::prove(
                &key,
                &witness,
                header,
                Zatoshis::from_u64(u64::from(fee) - 1).unwrap(),
                None,
                [[0; 512]; N],
                &mut rng,
            ),
            Err(ProvingError::FeeMismatch)
        ));
        let tx =
            Transaction::prove(&key, &witness, header, fee, None, [[0; 512]; N], &mut rng).unwrap();
        let mut bytes = Vec::new();
        tx.envelope().write(&mut bytes).unwrap();
        let tx = Transaction::parse(Envelope::read(bytes.as_slice()).unwrap()).unwrap();
        assert!(tx.verify(&key));
        for (i, pair) in tx.pairs().enumerate() {
            let output = JoinSplitOutput::from_parts(
                ExtractedNoteCommitment::from_bytes(&pair.cmx).unwrap(),
                EphemeralKeyBytes(pair.epk),
                pair.enc_ciphertext,
                pair.out_ciphertext,
            );
            let domain = IronwoodDomain::for_rho(Rho::from_bytes(&pair.nullifier).unwrap());
            let ivk = if i == 0 {
                recipient.to_ivk(Scope::External)
            } else {
                sender.to_ivk(Scope::Internal)
            };
            let (opened, _, _) =
                try_note_decryption(&domain, &PreparedIncomingViewingKey::new(&ivk), &output)
                    .unwrap();
            assert_eq!(opened, witness.outputs()[i]);
        }
        assert_rejects_changes(&tx, &key, header, fee);
    }

    fn assert_rejects_changes<const N: usize>(
        tx: &Transaction,
        key: &JoinSplitRecoveryKey<N>,
        header: Header,
        fee: Zatoshis,
    ) {
        struct Candidate {
            header: Header,
            fee: Zatoshis,
            anchor: [u8; 32],
            pairs: Vec<Pair>,
            proof: Vec<u8>,
        }

        // Rebuild from the original fields so mutations cannot leak between cases.
        let rejects = |edit: fn(&mut Candidate)| {
            let mut candidate = Candidate {
                header,
                fee,
                anchor: tx.anchor(),
                pairs: tx.pairs().collect(),
                proof: tx.proof().to_vec(),
            };
            edit(&mut candidate);
            let Candidate {
                header,
                fee,
                anchor,
                pairs,
                proof,
            } = candidate;
            let changed = Effects::new(header, fee, anchor, &pairs)
                .unwrap()
                .with_proof(proof)
                .unwrap();
            !changed.verify(key)
        };
        assert!(rejects(|tx| tx.header.expiry_height += 1));
        assert!(rejects(|tx| tx.header.consensus_branch_id ^= 1));
        assert!(rejects(|tx| tx.fee = Zatoshis::const_from_u64(1600)));
        assert!(rejects(|tx| tx.anchor[0] ^= 1));
        assert!(rejects(|tx| tx.pairs[0].enc_ciphertext[0] ^= 1));
        assert!(rejects(|tx| tx.pairs[0].payload[0] ^= 1));
        assert!(rejects(|tx| {
            let (first, rest) = tx.pairs.split_first_mut().unwrap();
            core::mem::swap(&mut first.nullifier, &mut rest[0].nullifier);
        }));
        assert!(rejects(|tx| tx.proof.truncate(tx.proof.len() - 1)));
        assert!(rejects(|tx| tx.proof.truncate(1)));
    }

    #[test]
    fn authorize_two_pairs() {
        round_trip::<2>()
    }

    #[test]
    fn authorize_five_pairs() {
        round_trip::<5>()
    }
}
