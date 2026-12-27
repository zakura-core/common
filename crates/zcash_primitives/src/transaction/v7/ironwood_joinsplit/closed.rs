//! Experimental closed-pool withdrawal with two Ironwood outputs.
//! Both proofs authorize the same transaction. Only the combined verifier
//! is exposed so a caller cannot accept just the output proof.
use super::{
    BundleId, BundleType, BundleVariant, Envelope, Error, IRONWOOD_JOINSPLIT, Pair, Transaction,
};
#[cfg(feature = "closed-pool-verification")]
use crate::transaction::sighash_v7::ironwood_joinsplit_digest;
use orchard::ClosedPoolStatement;
#[cfg(feature = "closed-pool-verification")]
use orchard::circuit::{
    OrchardRecoveryKey, SaplingRecoveryKey, ironwood_joinsplit::SpendingKeyJoinSplitKey,
};
use zcash_protocol::{TxId, value::Zatoshis};
#[cfg(feature = "closed-pool-transaction")]
use {
    super::{
        BundleData, Effects, Header, ProvingError, ValuePoolDelta, authorization::encrypted_pairs,
    },
    alloc::vec,
    core::num::NonZeroI64,
    orchard::circuit::{
        OrchardRecoveryWitness, SaplingRecoveryWitness,
        ironwood_joinsplit::SpendingKeyJoinSplitWitness,
    },
    rand_core::CryptoRng,
    zcash_protocol::memo::MemoBytes,
};

/// Experimental source identifiers.
pub const SAPLING: BundleId = BundleId::new(BundleType::SAPLING, BundleVariant::new(3));
/// Experimental Orchard withdrawal.
pub const ORCHARD: BundleId = BundleId::new(BundleType::ORCHARD, BundleVariant::new(3));

/// A checked transaction shape. The caller must still verify both proofs
/// and check both anchors and all nullifiers against the parent chain.
pub struct Transfer {
    inner: Transaction,
    source: ClosedPoolStatement,
}

/// Choose the verifying key for the pool named in the envelope.
#[cfg(feature = "closed-pool-verification")]
pub enum Verifier<'a> {
    /// A ZIP 32 Sapling account.
    Sapling(&'a SaplingRecoveryKey),
    /// An Orchard account.
    Orchard(&'a OrchardRecoveryKey),
}

/// Private wallet input and the corresponding compiled key.
#[cfg(feature = "closed-pool-transaction")]
pub enum Source<'a> {
    /// A ZIP 32 Sapling account.
    Sapling(&'a SaplingRecoveryKey, &'a SaplingRecoveryWitness),
    /// An Orchard account.
    Orchard(&'a OrchardRecoveryKey, &'a OrchardRecoveryWitness),
}

impl Transfer {
    /// Decode precisely one source, one two-pair Ironwood bundle and a fee.
    pub fn parse(envelope: Envelope) -> Result<Self, Error> {
        let [source, output] = envelope.effect_bundles() else {
            return Err(Error::Bundles);
        };
        let [proof, auth] = envelope.auth_bundles() else {
            return Err(Error::Bundles);
        };
        if !matches!(source.bundle, SAPLING | ORCHARD)
            || source.bundle != proof.bundle
            || output.bundle != IRONWOOD_JOINSPLIT
            || auth.bundle != output.bundle
        {
            return Err(Error::Bundles);
        }
        if proof.data.is_empty() {
            return Err(Error::MissingProof);
        }
        let [withdraw, deposit, fee] = envelope.value_pool_deltas() else {
            return Err(Error::Balance);
        };
        let balance = withdraw.value.get();
        if withdraw.bundle != source.bundle
            || deposit.bundle != IRONWOOD_JOINSPLIT
            || fee.bundle != BundleId::FEE
            || Zatoshis::from_nonnegative_i64(balance).is_err()
            || deposit.value.get() >= 0
            || fee.value.get() >= 0
            || balance
                .checked_add(deposit.value.get())
                .and_then(|x| x.checked_add(fee.value.get()))
                != Some(0)
        {
            return Err(Error::Balance);
        }
        let (fields, remainder) = source.data.as_chunks::<32>();
        let [_, a, b] = fields else {
            return Err(Error::Shape);
        };
        if !remainder.is_empty() {
            return Err(Error::Shape);
        }
        if a == b {
            return Err(Error::DuplicateInput);
        }
        let source = ClosedPoolStatement {
            root: fields[0],
            nullifiers: [*a, *b],
            balance,
        };
        // Reuse all pair, header and proof length checks of the standalone parser.
        let single = Envelope::new(
            *envelope.header(),
            alloc::vec![],
            alloc::vec![output.clone()],
            alloc::vec![auth.clone()],
        )
        .map_err(Error::Envelope)?;
        if Transaction::parse(single)?.pairs().len() != 2 {
            return Err(Error::Shape);
        }
        Ok(Self {
            inner: Transaction(envelope),
            source,
        })
    }
    /// Wire data including both proofs.
    pub fn envelope(&self) -> &Envelope {
        self.inner.envelope()
    }
    /// Closed pool bundle identifier.
    pub fn pool(&self) -> BundleId {
        self.envelope().effect_bundles()[0].bundle
    }
    /// Source anchor, nullifiers and withdrawal.
    pub fn source(&self) -> ClosedPoolStatement {
        self.source
    }
    /// Ironwood anchor.
    pub fn anchor(&self) -> [u8; 32] {
        self.inner.anchor()
    }
    /// Output records in tree order.
    pub fn pairs(&self) -> impl ExactSizeIterator<Item = Pair> + '_ {
        self.inner.pairs()
    }
    /// Effects identifier binding both bundles.
    pub fn txid(&self) -> TxId {
        self.inner.txid()
    }
    /// Commitment to both proofs.
    pub fn auth_digest(&self) -> [u8; 32] {
        self.inner.auth_digest()
    }
    /// Verify both statements against the same digest.
    #[cfg(feature = "closed-pool-verification")]
    pub fn verify(&self, key: Verifier<'_>, ironwood: &SpendingKeyJoinSplitKey<2>) -> bool {
        let hash = ironwood_joinsplit_digest(self.txid());
        let proof = &self.envelope().auth_bundles()[0].data;
        let valid = match (self.pool(), key) {
            (SAPLING, Verifier::Sapling(k)) => k.verify(self.source, hash, proof),
            (ORCHARD, Verifier::Orchard(k)) => k.verify(self.source, hash, proof),
            _ => false,
        };
        valid && self.inner.verify(ironwood)
    }
    /// Encrypt both outputs without memos, then bind both proofs to the final effects.
    /// Existing Ironwood inputs may fund part of the outputs. The net deposit
    /// plus the fee must equal the amount withdrawn from the closed pool.
    #[cfg(feature = "closed-pool-transaction")]
    pub fn prove(
        source: Source<'_>,
        key: &SpendingKeyJoinSplitKey<2>,
        witness: SpendingKeyJoinSplitWitness<2>,
        header: Header,
        fee: Zatoshis,
        rng: &mut impl CryptoRng,
    ) -> Result<Self, ProvingError> {
        let (bundle, effects) = match &source {
            Source::Sapling(_, w) => (SAPLING, w.effects()),
            Source::Orchard(_, w) => (ORCHARD, w.effects()),
        };
        let stmt = witness.statement();
        let fee = i64::from_le_bytes(fee.to_i64_le_bytes());
        if fee <= 0
            || stmt.value_balance >= 0
            || effects.balance.checked_add(stmt.value_balance) != Some(fee)
        {
            return Err(ProvingError::FeeMismatch);
        }
        let pairs = encrypted_pairs(&witness, None, [MemoBytes::empty().into_bytes(); 2], rng)?;
        let (_, _, mut outputs, _) =
            Effects::new(header, Zatoshis::ZERO, stmt.anchor.to_bytes(), &pairs)
                .map_err(ProvingError::Format)?
                .0
                .into_parts();
        let [a, b] = effects.nullifiers;
        outputs.insert(
            0,
            BundleData {
                bundle,
                data: [effects.root, a, b].concat(),
            },
        );
        let delta = |bundle, n| ValuePoolDelta {
            bundle,
            value: NonZeroI64::new(n).expect("checked nonzero transfer amounts"),
        };
        let deltas = vec![
            delta(bundle, effects.balance),
            delta(IRONWOOD_JOINSPLIT, stmt.value_balance),
            delta(BundleId::FEE, -fee),
        ];
        let unsigned = Envelope::new(header, deltas, outputs, vec![])
            .map_err(|e| ProvingError::Format(Error::Envelope(e)))?;
        let hash = ironwood_joinsplit_digest(super::ironwood_joinsplit_txid(&unsigned));
        let data = match source {
            Source::Sapling(k, w) => k.prove(w, hash),
            Source::Orchard(k, w) => k.prove(w, hash),
        }
        .map_err(ProvingError::Proof)?;
        let output = key.prove(&witness, &hash).map_err(ProvingError::Proof)?;
        let (header, deltas, outputs, _) = unsigned.into_parts();
        let envelope = Envelope::new(
            header,
            deltas,
            outputs,
            vec![
                BundleData { bundle, data },
                BundleData {
                    bundle: IRONWOOD_JOINSPLIT,
                    data: output.into_bytes(),
                },
            ],
        )
        .map_err(|e| ProvingError::Format(Error::Envelope(e)))?;
        Self::parse(envelope).map_err(ProvingError::Format)
    }
}

#[cfg(all(test, feature = "closed-pool-transaction"))]
mod tests {
    use super::parsing::{Change, changed, shift};
    use super::*;
    use alloc::vec::Vec;
    use orchard::{
        Note,
        circuit::{
            ClosedPoolPath, LegacyLeaf, RecoveryAnchor, RecoveryTree,
            ironwood_joinsplit::SpendingKeyJoinSplitInput,
        },
        keys::{Diversifier, FullViewingKey, PreparedIncomingViewingKey, Scope, SpendingKey},
        note::{ExtractedNoteCommitment, NoteVersion, RandomSeed, Rho},
        note_encryption::{IronwoodDomain, JoinSplitOutput, OrchardDomain, OrchardNoteEncryption},
        value::NoteValue,
    };
    use rand::{SeedableRng, rngs::StdRng};
    use sapling::{
        Rseed,
        note_encryption::{SaplingDomain, sapling_note_encryption},
        zip32::ExtendedSpendingKey,
    };
    use zakura_recovery_primitives::{Leaf, Rows};
    use zcash_note_encryption::{Domain, EphemeralKeyBytes, try_note_decryption};

    fn paths(notes: [(Leaf, [u8; 32], [u8; 52]); 2]) -> ([u8; 32], [ClosedPoolPath; 2]) {
        let pool = notes[0].0.pool();
        let rows = Rows::build(
            pool,
            (0..2).map(|i| notes[i].0.hash(i as u32)).collect(),
            0,
            0,
            pool.depth(),
        );
        (
            rows.root().unwrap(),
            core::array::from_fn(|i| ClosedPoolPath {
                position: i as u32,
                epk: notes[i].1,
                ciphertext: notes[i].2,
                siblings: rows.siblings(i).try_into().unwrap(),
            }),
        )
    }

    /// Changes to a proved transfer that still parse, by the part they change. Both proofs
    /// are made over the transaction digest, so each has to make verification fail.
    const TAMPERING: [(&str, Change); 18] = [
        ("closed pool root", |_, _, effects, _| {
            effects[0].data[0] ^= 1
        }),
        ("closed pool nullifier", |_, _, effects, _| {
            effects[0].data[32] ^= 1
        }),
        ("order of the closed pool nullifiers", |_, _, effects, _| {
            let (first, second) = effects[0].data[32..].split_at_mut(32);
            first.swap_with_slice(second);
        }),
        ("withdrawal, paid to the fee", |_, deltas, _, _| {
            shift(&mut deltas[0], 1);
            shift(&mut deltas[2], -1);
        }),
        ("withdrawal, paid to Ironwood", |_, deltas, _, _| {
            shift(&mut deltas[0], 1);
            shift(&mut deltas[1], -1);
        }),
        ("deposit, taken from the fee", |_, deltas, _, _| {
            shift(&mut deltas[1], -1);
            shift(&mut deltas[2], 1);
        }),
        ("expiry height", |header, _, _, _| header.expiry_height += 1),
        ("consensus branch", |header, _, _, _| {
            header.consensus_branch_id ^= 1
        }),
        ("Ironwood anchor", |_, _, effects, _| {
            effects[1].data[1] ^= 1
        }),
        ("Ironwood nullifier", |_, _, effects, _| {
            effects[1].data[33] ^= 1
        }),
        ("output commitment", |_, _, effects, _| {
            effects[1].data[33 + 32] ^= 1
        }),
        ("ephemeral key", |_, _, effects, _| {
            effects[1].data[33 + 64] ^= 1
        }),
        ("outgoing ciphertext", |_, _, effects, _| {
            effects[1].data[33 + 96 + 580] ^= 1
        }),
        ("opaque payload", |_, _, effects, _| {
            effects[1].data[33 + 96 + 580 + 80] ^= 1
        }),
        ("order of the pairs", |_, _, effects, _| {
            let (first, second) = effects[1].data[33..].split_at_mut(Pair::LEN);
            first.swap_with_slice(second);
        }),
        ("closed pool proof", |_, _, _, proofs| {
            proofs[0].data[100] ^= 1
        }),
        ("Ironwood proof", |_, _, _, proofs| proofs[1].data[100] ^= 1),
        ("proofs, exchanged", |_, _, _, proofs| {
            let (first, second) = proofs.split_at_mut(1);
            core::mem::swap(&mut first[0].data, &mut second[0].data);
        }),
    ];

    #[test]
    fn closed_pool_transfers_bind_both_proofs_to_the_encrypted_outputs() {
        recover_and_spend(false);
    }

    #[test]
    fn existing_ironwood_notes_can_contribute_to_the_outputs() {
        recover_and_spend(true);
    }

    fn recover_and_spend(include_ironwood: bool) {
        let mut rng = StdRng::seed_from_u64(213);
        let mut parent = ExtendedSpendingKey::master(&[9; 32]);
        for _ in 0..u8::MAX - 1 {
            parent = parent.derive_child(zip32::ChildIndex::hardened(0));
        }
        let child = parent.derive_child(zip32::ChildIndex::hardened(1));
        let notes = [1, 2].map(|i| {
            sapling::Note::from_parts(
                child.default_address().1,
                sapling::value::NoteValue::from_raw(100_000),
                Rseed::AfterZip212([i; 32]),
            )
        });
        let (root, path) = paths(notes.each_ref().map(|note| {
            let enc = sapling_note_encryption(None, note.clone(), [0; 512], &mut rng);
            let epk = SaplingDomain::epk_bytes(enc.epk()).0;
            let ct = enc.encrypt_note_plaintext()[..52].try_into().unwrap();
            (Leaf::sapling(&note.cmu().to_bytes(), &epk, &ct), epk, ct)
        }));
        let inputs = core::array::from_fn(|i| (notes[i].clone(), zip32::Scope::External, path[i]));
        // Only the depth differs, so a wrapping derivation would accept the same notes.
        let mut bytes = parent.to_bytes();
        bytes[0] = u8::MAX;
        let deepest = ExtendedSpendingKey::from_bytes(&bytes).unwrap();
        assert!(SaplingRecoveryWitness::new(&deepest, 1, root, inputs.clone()).is_none());
        let sapling = SaplingRecoveryWitness::new(&parent, 1, root, inputs).unwrap();
        let sk = SpendingKey::from_bytes([7; 32]).unwrap();
        let fvk = FullViewingKey::from(&sk);
        let address = fvk.address(Diversifier::from_bytes([0; 11]), Scope::External);
        let notes = [1, 2].map(|i| {
            let rho = Rho::from_bytes(&[i; 32]).unwrap();
            Note::from_parts(
                address,
                NoteValue::from_raw(100_000),
                rho,
                RandomSeed::from_bytes([9; 32], &rho).unwrap(),
                NoteVersion::V2,
            )
            .unwrap()
        });
        let (root, path) = paths(notes.map(|note| {
            let enc = OrchardNoteEncryption::new(None, note, [0; 512]);
            let epk = OrchardDomain::epk_bytes(enc.epk()).0;
            let ct = enc.encrypt_note_plaintext()[..52].try_into().unwrap();
            (
                Leaf::orchard(
                    &ExtractedNoteCommitment::from(note.commitment()).to_bytes(),
                    &note.rho().to_bytes(),
                    &epk,
                    &ct,
                ),
                epk,
                ct,
            )
        }));
        let orchard = OrchardRecoveryWitness::new(
            sk,
            root,
            core::array::from_fn(|i| (notes[i], Scope::External, path[i])),
        )
        .unwrap();
        let sap = SaplingRecoveryKey::compile().unwrap();
        let orc = OrchardRecoveryKey::compile().unwrap();
        let iw = SpendingKeyJoinSplitKey::new().unwrap();
        let recipient = SpendingKey::from_bytes([8; 32]).unwrap();
        let receiver = FullViewingKey::from(&recipient);
        let destination = receiver.address(Diversifier::from_bytes([0; 11]), Scope::External);
        let ivk = PreparedIncomingViewingKey::new(&receiver.to_ivk(Scope::External));
        let rejected = |transfer: &Transfer| {
            !transfer.verify(Verifier::Sapling(&sap), &iw)
                && !transfer.verify(Verifier::Orchard(&orc), &iw)
        };
        let mut envelopes = Vec::new();
        for source in [
            Source::Sapling(&sap, &sapling),
            Source::Orchard(&orc, &orchard),
        ] {
            let mut inputs =
                core::array::from_fn(|_| SpendingKeyJoinSplitInput::dummy(&fvk, &mut rng));
            let (anchor, amount) = if include_ironwood {
                let rho = Rho::from_bytes(&[3; 32]).unwrap();
                let note = Note::from_parts(
                    address,
                    NoteValue::from_raw(10_000),
                    rho,
                    RandomSeed::from_bytes([4; 32], &rho).unwrap(),
                    NoteVersion::V3,
                )
                .unwrap();
                let leaf = LegacyLeaf::from(&note);
                let tree = RecoveryTree::build([leaf]).unwrap();
                inputs[0] = SpendingKeyJoinSplitInput::new(note, tree.path(0, leaf).unwrap());
                (tree.anchor(), 41_000)
            } else {
                (RecoveryAnchor::from_bytes([7; 32]), 36_000)
            };
            let outputs = [(destination, NoteValue::from_raw(amount)); 2];
            let witness =
                SpendingKeyJoinSplitWitness::new(sk, anchor, inputs, outputs, &mut rng).unwrap();
            let header = Header {
                consensus_branch_id: 0x3d9f4c21,
                expiry_height: 200,
            };
            let tx = Transfer::prove(
                source,
                &iw,
                witness,
                header,
                Zatoshis::const_from_u64(128000),
                &mut rng,
            )
            .unwrap();
            let mut bytes = Vec::new();
            tx.envelope().write(&mut bytes).unwrap();
            assert!(bytes.len() < 2_000_000, "transaction must fit in a block");
            let envelope = Envelope::read(&bytes[..]).unwrap();
            assert!(Transaction::parse(envelope.clone()).is_err());
            let decoded = Transfer::parse(envelope.clone()).unwrap();
            assert_eq!(tx.txid(), decoded.txid());
            let mut recovered = Vec::new();
            for pair in decoded.pairs() {
                let output = JoinSplitOutput::from_parts(
                    ExtractedNoteCommitment::from_bytes(&pair.cmx).unwrap(),
                    EphemeralKeyBytes(pair.epk),
                    pair.enc_ciphertext,
                    pair.out_ciphertext,
                );
                let domain = IronwoodDomain::for_rho(Rho::from_bytes(&pair.nullifier).unwrap());
                let (note, received_at, memo) =
                    try_note_decryption(&domain, &ivk, &output).unwrap();
                assert_eq!(received_at, destination);
                assert_eq!(note.value().inner(), amount);
                recovered.push(note);
                assert_eq!(memo, MemoBytes::empty().into_bytes());
            }
            let verifier = || {
                if tx.pool() == SAPLING {
                    Verifier::Sapling(&sap)
                } else {
                    Verifier::Orchard(&orc)
                }
            };
            assert!(decoded.verify(verifier(), &iw));
            // Spend only the notes recovered from the serialized transaction.
            let leaves = recovered.iter().map(LegacyLeaf::from).collect::<Vec<_>>();
            let tree = RecoveryTree::build(leaves.iter().copied()).unwrap();
            let spend_inputs = core::array::from_fn(|i| {
                SpendingKeyJoinSplitInput::new(
                    recovered[i],
                    tree.path(i as u32, leaves[i]).unwrap(),
                )
            });
            let fee = super::super::minimum_fee(2).unwrap();
            let change = amount - u64::from(fee) / 2;
            let spend = SpendingKeyJoinSplitWitness::new(
                recipient,
                tree.anchor(),
                spend_inputs,
                [(address, NoteValue::from_raw(change)); 2],
                &mut rng,
            )
            .unwrap();
            let paid = Transaction::prove(
                &iw,
                spend,
                header,
                fee,
                None,
                [MemoBytes::empty().into_bytes(); 2],
                &mut rng,
            )
            .unwrap();
            let mut wire = Vec::new();
            paid.envelope().write(&mut wire).unwrap();
            let parsed = Transaction::parse(Envelope::read(wire.as_slice()).unwrap()).unwrap();
            assert!(parsed.verify(&iw));

            for (part, change) in TAMPERING {
                let tampered = Transfer::parse(changed(&envelope, change))
                    .unwrap_or_else(|error| panic!("{part} no longer parses: {error:?}"));
                assert!(!tampered.verify(verifier(), &iw), "{part}");
            }
            // The other pool's key, and the other pool's name with either key.
            let (other, renamed) = if tx.pool() == SAPLING {
                (Verifier::Orchard(&orc), ORCHARD)
            } else {
                (Verifier::Sapling(&sap), SAPLING)
            };
            assert!(!decoded.verify(other, &iw));
            let renamed = changed(&envelope, |_, deltas, effects, proofs| {
                deltas[0].bundle = renamed;
                effects[0].bundle = renamed;
                proofs[0].bundle = renamed;
            });
            assert!(rejected(&Transfer::parse(renamed).unwrap()));
            envelopes.push(envelope.clone());
            let (h, d, mut e, a) = envelope.into_parts();
            e[1].data[150] ^= 1;
            let changed = Transfer::parse(Envelope::new(h, d, e, a).unwrap()).unwrap();
            assert!(!changed.verify(verifier(), &iw));
        }
        // One transfer's withdrawal does not pay for the other's outputs, though the two
        // move the same amounts.
        for (source, outputs) in [(0, 1), (1, 0)] {
            let spliced = changed(&envelopes[source], |_, _, effects, proofs| {
                effects[1] = envelopes[outputs].effect_bundles()[1].clone();
                proofs[1] = envelopes[outputs].auth_bundles()[1].clone();
            });
            assert!(rejected(&Transfer::parse(spliced).unwrap()));
        }
    }
}

/// The shapes that the parser refuses. These need no proof, so they run in every build.
#[cfg(test)]
mod parsing {
    use super::super::{BundleData, Effects, Header, MAX_V7_EXPIRY_HEIGHT, ValuePoolDelta};
    use super::*;
    use alloc::{vec, vec::Vec};
    use core::num::NonZeroI64;
    use orchard::bundle::opaque_payloads::OPAQUE_PAYLOAD_LEN;

    /// A change to the header, the value pool deltas, the effects and the proofs.
    pub(super) type Change =
        fn(&mut Header, &mut Vec<ValuePoolDelta>, &mut Vec<BundleData>, &mut Vec<BundleData>);

    /// The envelope after `change`, which has to keep the generic v7 rules.
    pub(super) fn changed(
        envelope: &Envelope,
        change: impl FnOnce(
            &mut Header,
            &mut Vec<ValuePoolDelta>,
            &mut Vec<BundleData>,
            &mut Vec<BundleData>,
        ),
    ) -> Envelope {
        let (mut header, mut deltas, mut effects, mut proofs) = envelope.clone().into_parts();
        change(&mut header, &mut deltas, &mut effects, &mut proofs);
        Envelope::new(header, deltas, effects, proofs).expect("the generic v7 rules still hold")
    }

    fn set(delta: &mut ValuePoolDelta, value: i64) {
        delta.value = NonZeroI64::new(value).expect("a nonzero delta");
    }

    /// Add `amount` to a delta, which must not cancel it.
    #[cfg(feature = "closed-pool-transaction")]
    pub(super) fn shift(delta: &mut ValuePoolDelta, amount: i64) {
        set(delta, delta.value.get() + amount);
    }

    /// A Sapling transfer of the right shape, whose proofs are placeholders: ten leave the
    /// closed pool, seven enter Ironwood and three pay the fee.
    fn transfer(pairs: u8) -> Envelope {
        let header = Header {
            consensus_branch_id: 1,
            expiry_height: 10,
        };
        let pairs: Vec<_> = (0..pairs)
            .map(|index| Pair {
                nullifier: [index; 32],
                cmx: [0; 32],
                epk: [0; 32],
                enc_ciphertext: [0; 580],
                out_ciphertext: [0; 80],
                payload: [0; OPAQUE_PAYLOAD_LEN],
            })
            .collect();
        let (_, _, mut effects, _) = Effects::new(header, Zatoshis::ZERO, [0; 32], &pairs)
            .unwrap()
            .0
            .into_parts();
        effects.insert(
            0,
            BundleData {
                bundle: SAPLING,
                data: [[1; 32], [2; 32], [3; 32]].concat(),
            },
        );
        let delta = |bundle, value| ValuePoolDelta {
            bundle,
            value: NonZeroI64::new(value).unwrap(),
        };
        let proof = |bundle| BundleData {
            bundle,
            data: vec![1],
        };
        Envelope::new(
            header,
            vec![
                delta(SAPLING, 10),
                delta(IRONWOOD_JOINSPLIT, -7),
                delta(BundleId::FEE, -3),
            ],
            effects,
            vec![proof(SAPLING), proof(IRONWOOD_JOINSPLIT)],
        )
        .unwrap()
    }

    fn relabel(
        bundle: BundleId,
        index: usize,
    ) -> impl Fn(&mut Header, &mut Vec<ValuePoolDelta>, &mut Vec<BundleData>, &mut Vec<BundleData>)
    {
        move |_, deltas, effects, proofs| {
            deltas[index].bundle = bundle;
            effects[index].bundle = bundle;
            proofs[index].bundle = bundle;
        }
    }

    #[test]
    fn parsing_accepts_one_closed_pool_and_two_ironwood_pairs() {
        let sapling = transfer(2);
        assert!(Transfer::parse(sapling.clone()).is_ok_and(|parsed| parsed.pool() == SAPLING));
        let orchard = changed(&sapling, relabel(ORCHARD, 0));
        assert!(Transfer::parse(orchard).is_ok_and(|parsed| parsed.pool() == ORCHARD));
    }

    #[test]
    fn parsing_rejects_every_other_shape() {
        let transfer = transfer(2);
        let rejection = |change: Change| Transfer::parse(changed(&transfer, change)).err();

        let bundles: [Change; 3] = [
            // No closed pool.
            |_, deltas, effects, proofs| {
                deltas.remove(0);
                effects.remove(0);
                proofs.remove(0);
            },
            // No proof for the closed pool.
            |_, _, _, proofs| {
                proofs.remove(0);
            },
            // No proof for Ironwood.
            |_, _, _, proofs| {
                proofs.pop();
            },
        ];
        for (case, change) in bundles.into_iter().enumerate() {
            let error = rejection(change);
            assert!(matches!(error, Some(Error::Bundles)), "{case}: {error:?}");
        }
        // The ordinary Sapling and Ironwood bundles are not the ones of a closed transfer.
        for (bundle, index) in [(BundleId::SAPLING, 0), (BundleId::IRONWOOD, 1)] {
            let error = Transfer::parse(changed(&transfer, relabel(bundle, index))).err();
            assert!(matches!(error, Some(Error::Bundles)), "{bundle}: {error:?}");
        }

        let proofs: [Change; 2] = [
            |_, _, _, proofs| proofs[0].data.clear(),
            |_, _, _, proofs| proofs[1].data.clear(),
        ];
        for (case, change) in proofs.into_iter().enumerate() {
            let error = rejection(change);
            assert!(
                matches!(error, Some(Error::MissingProof)),
                "{case}: {error:?}"
            );
        }

        let balance: [Change; 6] = [
            // No fee.
            |_, deltas, _, _| {
                deltas.pop();
            },
            // Value enters the closed pool.
            |_, deltas, _, _| set(&mut deltas[0], -10),
            // Value leaves Ironwood.
            |_, deltas, _, _| set(&mut deltas[1], 7),
            // The fee is paid to the sender.
            |_, deltas, _, _| set(&mut deltas[2], 3),
            // One zatoshi is unaccounted for.
            |_, deltas, _, _| set(&mut deltas[2], -2),
            // More leaves the closed pool than can exist, though the deltas still cancel.
            |_, deltas, _, _| {
                set(&mut deltas[0], i64::MAX);
                set(&mut deltas[1], 3 - i64::MAX);
            },
        ];
        for (case, change) in balance.into_iter().enumerate() {
            let error = rejection(change);
            assert!(matches!(error, Some(Error::Balance)), "{case}: {error:?}");
        }

        let shape: [Change; 3] = [
            // One nullifier.
            |_, _, effects, _| effects[0].data.truncate(64),
            // A byte after the second nullifier.
            |_, _, effects, _| effects[0].data.push(0),
            // A truncated pair.
            |_, _, effects, _| {
                effects[1].data.pop();
            },
        ];
        for (case, change) in shape.into_iter().enumerate() {
            let error = rejection(change);
            assert!(matches!(error, Some(Error::Shape)), "{case}: {error:?}");
        }
        // The standalone JoinSplit allows five pairs. A closed transfer makes two.
        let error = Transfer::parse(self::transfer(5)).err();
        assert!(matches!(error, Some(Error::Shape)), "{error:?}");

        let duplicates: [Change; 2] = [
            // The same closed pool nullifier twice.
            |_, _, effects, _| effects[0].data.copy_within(32..64, 64),
            // The same Ironwood nullifier twice.
            |_, _, effects, _| effects[1].data.copy_within(33..65, 33 + Pair::LEN),
        ];
        for (case, change) in duplicates.into_iter().enumerate() {
            let error = rejection(change);
            assert!(
                matches!(error, Some(Error::DuplicateInput)),
                "{case}: {error:?}"
            );
        }

        let error = rejection(|header, _, _, _| header.expiry_height = MAX_V7_EXPIRY_HEIGHT + 1);
        assert!(matches!(error, Some(Error::Expiry)), "{error:?}");
    }
}
