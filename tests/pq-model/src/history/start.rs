//! The chain that a history starts with: what people had before the pools closed.

use std::{
    collections::{BTreeMap, BTreeSet},
    sync::OnceLock,
};

use orchard::{
    NoteVersion,
    keys::{Diversifier, Scope},
    note::ExtractedNoteCommitment,
    note_encryption::{OrchardDomain, OrchardNoteEncryption},
};
use rand::{Rng, rngs::StdRng};
use sapling::{
    Rseed,
    note_encryption::{SaplingDomain, sapling_note_encryption},
    value::NoteValue,
};
use zcash_note_encryption::Domain;

use super::generators::amount;
use crate::{
    comparison::Disagreement,
    history::{
        chain::{Chain, Route, Truth},
        ideal::Sent,
        ledger::{Coin, Pool, State},
        mutations::Mistake,
        wallet::{self, Keys, OrchardNote, Received, SaplingNote, Wallet},
    },
    input::Input as Bytes,
    reference::{LegacyOutput, MAX_MONEY, PqCoin},
};

/// The locks of the PQ coins. Several coins have the first, so that they can share an
/// authorization.
pub(super) const LOCKS: [[u8; 32]; 2] = [[0xa1; 32], [0xb2; 32]];
/// The height of the first block.
const HEIGHT: u32 = 1000;
const PEOPLE: usize = 3;
/// The notes that each person has in each pool.
const SAPLING: usize = 2;
const ORCHARD: usize = 3;
const IRONWOOD: usize = 3;
const COINS: usize = 5;
/// Everything that gets an amount, so that all of it together is money.
const AMOUNTS: usize = PEOPLE * (SAPLING + ORCHARD + IRONWOOD) + COINS;

/// The keys are slow to derive, and every history has the same.
fn people() -> &'static [Keys; PEOPLE] {
    static PEOPLE: OnceLock<[Keys; 3]> = OnceLock::new();
    PEOPLE.get_or_init(|| [1, 2, 3].map(Keys::new))
}

pub(super) fn chain(
    bytes: &mut Bytes<'_>,
    rng: &mut StdRng,
    mistake: Mistake,
) -> Result<Chain, Disagreement> {
    let most = [10, 1_000_000, MAX_MONEY as u64 / AMOUNTS as u64][bytes.below(3)];
    let mut state = State {
        height: HEIGHT,
        nullifiers: Pool::ALL.map(|pool| (pool, BTreeSet::new())).into(),
        pools: Pool::ALL.map(|pool| (pool, 0)).into(),
        ..State::default()
    };
    let mut truth = Truth::default();
    let mut closed_nullifiers = BTreeSet::new();
    // The first note of the last person in each pool is spent already.
    let mut add = |id: (Pool, u32), value: u64, nullifier: [u8; 32], spent: bool| {
        if value == 0 {
            return;
        }
        if id.0 != Pool::Ironwood {
            closed_nullifiers.insert((id.0, nullifier));
        }
        if spent {
            state
                .nullifiers
                .get_mut(&id.0)
                .expect("it has every pool")
                .insert(nullifier);
            truth.spent.insert(id, Route::Ordinary);
        } else {
            *state.pools.get_mut(&id.0).expect("it has every pool") += i128::from(value);
            truth.unspent.insert(id, value);
        }
    };
    let mut wallets = vec![];
    for (person, keys) in people().iter().enumerate() {
        let last = person + 1 == PEOPLE;
        let place = |each: usize, index: usize| (person * each + index) as u32;
        let scope = |index: usize| [Scope::External, Scope::Internal][index % 2];
        let sapling: Vec<_> = (0..SAPLING)
            .map(|index| {
                // A withdrawal takes only notes with value.
                let value = 1 + amount(bytes, most - 1);
                let note = sapling_note(keys, scope(index), value, index == 0, rng);
                let (note, sent) = note;
                let position = place(SAPLING, index);
                let nullifier = note
                    .nf(&keys.sapling.to_nk(scope(index)), position.into())
                    .0;
                add(
                    (Pool::Sapling, position),
                    value,
                    nullifier,
                    last && index == 0,
                );
                SaplingNote {
                    note,
                    scope: scope(index),
                    position,
                    sent,
                }
            })
            .collect();
        let orchard = (0..ORCHARD)
            .map(|index| {
                let value = amount(bytes, most).max(u64::from(index == 0));
                let position = place(ORCHARD, index);
                let note = orchard_note(keys, scope(index), value, position, rng);
                let nullifier = note.note.nullifier(&keys.old).to_bytes();
                add(
                    (Pool::Orchard, position),
                    value,
                    nullifier,
                    last && index == 0,
                );
                note
            })
            .collect();
        let received = (0..IRONWOOD)
            .map(|index| {
                let value = amount(bytes, most).max(u64::from(index == 0));
                let address = (keys.old).address(Diversifier::from_bytes([9; 11]), scope(index));
                let rho = wallet::new_rho(rng);
                let note = wallet::new_note(address, value, rho, NoteVersion::V3, rng);
                let position = place(IRONWOOD, index);
                let nullifier = note.nullifier(&keys.old).to_bytes();
                add(
                    (Pool::Ironwood, position),
                    value,
                    nullifier,
                    last && index == 0,
                );
                Received { note, position }
            })
            .collect();
        wallets.push(Wallet {
            keys: keys.clone(),
            sapling,
            orchard,
            received,
        });
    }
    state.notes = (wallets.iter())
        .flat_map(|wallet| &wallet.received)
        .map(|note| {
            let cmx = ExtractedNoteCommitment::from(note.note.commitment());
            (cmx.to_bytes(), note.note.rho().to_bytes())
        })
        .collect();
    for index in 0..COINS {
        let value = amount(bytes, most) as i64;
        let mut outpoint = [0; 36];
        rng.fill_bytes(&mut outpoint[..32]);
        let coin = match index {
            0 | 1 => Coin::Legacy(LegacyOutput {
                value,
                script: vec![0x76; 25],
            }),
            _ => Coin::Pq(PqCoin {
                value,
                commitment: LOCKS[index / 4],
            }),
        };
        state.transparent += i128::from(value);
        state.coins.insert(outpoint, coin);
    }
    let closed = BTreeMap::from([
        (Pool::Sapling, wallet::sapling_tree(&wallets).root()),
        (Pool::Orchard, orchard_root(&wallets)),
    ]);
    Chain::new(state, closed, truth, closed_nullifiers, wallets, mistake)
}

/// The root of the closed Orchard pool, as production and the model compute it.
fn orchard_root(wallets: &[Wallet]) -> [u8; 32] {
    let model = wallet::orchard_tree(wallets).root();
    let actions: Vec<_> = (wallet::orchard_notes(wallets).into_iter())
        .map(OrchardNote::action)
        .collect();
    let production = orchard::circuit::OrchardRecoveryTree::build(&actions);
    let production = production.expect("the pool has notes").anchor();
    assert_eq!(production.to_bytes(), model, "Orchard root");
    model
}

fn sapling_note(
    keys: &Keys,
    scope: Scope,
    value: u64,
    before_zip_212: bool,
    rng: &mut StdRng,
) -> (sapling::Note, Sent) {
    let incoming = keys.sapling.to_ivk(scope);
    let address = (0..=u8::MAX)
        .find_map(|byte| incoming.to_payment_address(sapling::Diversifier([byte; 11])))
        .expect("half of the diversifiers give an address");
    let mut seed = [0; 32];
    rng.fill_bytes(&mut seed);
    let seed = match before_zip_212 {
        true => Rseed::BeforeZip212(jubjub::Fr::from_bytes_wide(
            &[seed; 2].concat().try_into().unwrap(),
        )),
        false => Rseed::AfterZip212(seed),
    };
    let note = sapling::Note::from_parts(address, NoteValue::from_raw(value), seed);
    let encryption = sapling_note_encryption(None, note.clone(), [0; 512], rng);
    let ciphertext = encryption.encrypt_note_plaintext();
    let start = *ciphertext.first_chunk().expect("the note comes first");
    let key = SaplingDomain::epk_bytes(encryption.epk()).0;
    (note, (key, start))
}

fn orchard_note(
    keys: &Keys,
    scope: Scope,
    value: u64,
    position: u32,
    rng: &mut StdRng,
) -> OrchardNote {
    let address = keys.old.address(Diversifier::from_bytes([8; 11]), scope);
    let rho = wallet::new_rho(rng);
    let note = wallet::new_note(address, value, rho, NoteVersion::V2, rng);
    let encryption = OrchardNoteEncryption::new(None, note, [0; 512]);
    let ciphertext = encryption.encrypt_note_plaintext();
    let start = *ciphertext.first_chunk().expect("the note comes first");
    OrchardNote {
        note,
        position,
        sent: (OrchardDomain::epk_bytes(encryption.epk()).0, start),
    }
}
