//! A withdrawal is the sole input and the PQ transparent output is its sole destination.
use alloc::vec;
use orchard::ClosedPoolStatement;
use transparent::pq::ParameterSet;
use zcash_protocol::value::Zatoshis;

use super::super::{
    BundleData, BundleId, Header, MAX_V7_EXPIRY_HEIGHT, PqParts, PqTxOut,
    sapling_withdrawal::Effects,
};
use super::ironwood_joinsplit::{Edit, edited, header, sent};
use crate::transaction::{Authorized, Transaction};

const FEE: Zatoshis = Zatoshis::const_from_u64(10_000);

fn statement() -> ClosedPoolStatement {
    ClosedPoolStatement {
        root: [1; 32],
        nullifiers: [[2; 32], [3; 32]],
        balance: 200_000,
    }
}

fn destination() -> PqTxOut {
    PqTxOut::new(
        Zatoshis::const_from_u64(190_000),
        ParameterSet::Bonsai,
        [4; 32],
    )
}

pub(super) fn withdrawal() -> Transaction {
    Effects::new(header(), statement(), destination(), FEE)
        .unwrap()
        .authorize(vec![1])
        .unwrap()
}

#[test]
fn withdrawal_funds_only_the_pq_output_and_fee() {
    let tx = sent(&withdrawal());
    assert_eq!(
        tx.pq_shielded_heap_bytes(),
        Some(core::mem::size_of::<PqTxOut>() + 1)
    );
    assert!(matches!(tx.pq_shielded(),
        Some(super::super::pq_shielded::Operation::SaplingWithdrawal { withdrawal, output })
        if withdrawal.statement() == statement() && *output == destination()));
    let quote = tx.pq_shielded().unwrap().fee_inputs().unwrap();
    assert_eq!(quote.logical_actions(), Some(140));
    assert_eq!(quote.minimum_fee().map(u64::from), Some(56_000));
    assert_eq!(tx.sapling_withdrawal().unwrap().statement(), statement());
    assert_eq!(tx.pq_parts().unwrap().outputs(), &[destination()]);
    assert!(tx.pq_parts().unwrap().inputs().is_empty());
    assert!(tx.ironwood_joinsplits().is_none());
    assert!(tx.sapling_bundle().is_none());
    assert!(tx.transparent_bundle().is_none());
    assert!(Effects::new(header(), statement(), destination(), Zatoshis::ZERO).is_err());
    let late = Header {
        expiry_height: MAX_V7_EXPIRY_HEIGHT + 1,
        ..header()
    };
    let late = Effects::new(late, statement(), destination(), FEE);
    assert!(late.and_then(|effects| effects.authorize(vec![1])).is_err());
    let zero = PqTxOut::new(Zatoshis::ZERO, ParameterSet::Bonsai, [4; 32]);
    assert!(
        Effects::new(
            header(),
            statement(),
            zero,
            Zatoshis::const_from_u64(200_000)
        )
        .is_err()
    );
    for balance in [-1, 0, 199_999, 200_001, i64::MAX] {
        let bad = ClosedPoolStatement {
            balance,
            ..statement()
        };
        assert!(Effects::new(header(), bad, destination(), FEE).is_err());
    }
    for outputs in [
        vec![],
        vec![destination(), destination()],
        vec![PqTxOut::new(FEE, ParameterSet::Bonsai, [4; 32])],
    ] {
        let mapped = withdrawal().into_data().map_bundles::<Authorized>(
            |b| b,
            |b| b,
            |b| b,
            |_| Some(PqParts::from_parts(vec![], outputs)),
        );
        assert!(mapped.freeze().is_err());
    }
}

#[test]
fn reject_mixed_bundles_extra_outputs_and_missing_proofs_at_decode() {
    let tx = withdrawal();
    for change in [
        (|(_, _, effects, _)| effects[0].data[0] = 1) as Edit,
        |(_, _, effects, _)| effects[0].data[1] = 1,
        |(_, _, effects, _)| effects[0].data[2] = 1,
        |(_, _, effects, _)| {
            effects[0].data[3] = 2;
            destination().write(&mut effects[0].data).unwrap();
        },
        |(_, _, effects, _)| effects[0].data.push(0),
        |(_, _, effects, _)| effects[0].data[4] ^= 1,
        |(_, _, effects, _)| effects[1].data.copy_within(32..64, 64),
        |(_, _, effects, _)| effects[1].data.push(0),
        |(_, _, effects, _)| {
            effects.push(BundleData {
                bundle: BundleId::IRONWOOD_JOINSPLIT,
                data: vec![1],
            })
        },
        |(_, _, effects, _)| {
            effects.push(BundleData {
                bundle: BundleId::ORCHARD_KEY_SWITCH,
                data: vec![1],
            })
        },
        |(header, ..)| header.expiry_height = MAX_V7_EXPIRY_HEIGHT + 1,
        |(_, _, _, auth)| auth.clear(),
        |(_, _, _, auth)| auth[0].data.clear(),
        |(_, _, _, auth)| {
            auth.insert(
                0,
                BundleData {
                    bundle: BundleId::TRANSPARENT,
                    data: vec![1],
                },
            )
        },
        |(_, deltas, ..)| {
            deltas.remove(0);
        },
        |(_, deltas, ..)| {
            deltas.pop();
        },
    ] {
        assert!(Transaction::from_v7_envelope_with_pq_shielded(edited(&tx, change)).is_err());
    }
}

#[cfg(feature = "pq-shielded-transaction")]
mod proofs {
    use super::*;
    use crate::transaction::v7::pq_shielded::Verifier;
    use orchard::{
        PreQuantumSpendLimit,
        circuit::{ClosedPoolPath, RecoveryAnchor, SaplingRecoveryKey, SaplingRecoveryWitness},
    };
    use rand::{SeedableRng, rngs::StdRng};
    use sapling::{
        Rseed,
        note_encryption::{SaplingDomain, sapling_note_encryption},
        zip32::ExtendedSpendingKey,
    };
    use transparent::pq::{bonsai, single_key};
    use zakura_recovery_primitives::{Leaf, Rows};
    use zcash_note_encryption::Domain;
    use zcash_protocol::value::ZatBalance;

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

    /// The value of each note.
    const NOTE: u64 = 100_000;

    /// The public type of a limit of `zatoshis`.
    fn limit(zatoshis: u64) -> PreQuantumSpendLimit {
        PreQuantumSpendLimit::from_zatoshis(zatoshis).unwrap()
    }

    /// Two notes under their account's parent, or a single one under the account's own key.
    fn witness(rng: &mut StdRng, single: bool) -> SaplingRecoveryWitness {
        let parent = ExtendedSpendingKey::master(&[9; 32]);
        let child = parent.derive_child(zip32::ChildIndex::hardened(1));
        let notes = [1, 2].map(|i| {
            sapling::Note::from_parts(
                child.default_address().1,
                sapling::value::NoteValue::from_raw(NOTE),
                Rseed::AfterZip212([i; 32]),
            )
        });
        let (root, path) = paths(notes.each_ref().map(|note| {
            let enc = sapling_note_encryption(None, note.clone(), [0; 512], rng);
            let epk = SaplingDomain::epk_bytes(enc.epk()).0;
            let ct = enc.encrypt_note_plaintext()[..52].try_into().unwrap();
            (Leaf::sapling(&note.cmu().to_bytes(), &epk, &ct), epk, ct)
        }));
        let inputs = core::array::from_fn(|i| (notes[i].clone(), zip32::Scope::External, path[i]));
        if single {
            let anchor = RecoveryAnchor::from_bytes(root);
            SaplingRecoveryWitness::single_exported(&child, anchor, inputs[0].clone(), rng).unwrap()
        } else {
            SaplingRecoveryWitness::new(&parent, 1, root, inputs).unwrap()
        }
    }

    #[test]
    #[cfg_attr(debug_assertions, ignore = "requires release proof generation")]
    fn recover_one_or_two_notes_into_a_pq_transparent_output() {
        let sapling = SaplingRecoveryKey::compile().unwrap();
        let mut rng = StdRng::seed_from_u64(43);
        // The largest limit is above every amount of money.
        for (single, public) in [(false, NOTE), (true, NOTE), (true, i64::MAX as u64)] {
            let witness = witness(&mut rng, single);
            let statement = witness.effects();
            let key = bonsai::SigningKey::from_seed(
                bonsai::KeyMode::Regular,
                &[7 + u8::from(single); bonsai::SEED_BYTES],
            );
            let commitment =
                single_key::commitment(ParameterSet::Bonsai, &key.public_key()).unwrap();
            let value = Zatoshis::from_nonnegative_i64(
                statement.balance - i64::from(ZatBalance::from(FEE)),
            )
            .unwrap();
            let output = PqTxOut::new(value, ParameterSet::Bonsai, commitment);
            let effects = Effects::new(header(), statement, output, FEE).unwrap();
            let txid = effects.txid();
            let proof = sapling
                .prove(&witness, limit(public), effects.sighash())
                .unwrap();
            let tx = sent(&effects.authorize(proof).unwrap());
            assert_eq!(tx.txid(), txid);
            assert_eq!(tx.sapling_withdrawal().unwrap().statement(), statement);
            assert_eq!(tx.pq_parts().unwrap().outputs(), &[output]);
            for other in [public, 0, NOTE - 1, NOTE + 1] {
                let keys = Verifier::SaplingWithdrawal {
                    sapling: &sapling,
                    frozen_root: statement.root,
                    pre_quantum_spend_limit: limit(other),
                };
                assert_eq!(tx.verify_pq_shielded(keys), other == public, "{other}");
            }
        }
    }
}
