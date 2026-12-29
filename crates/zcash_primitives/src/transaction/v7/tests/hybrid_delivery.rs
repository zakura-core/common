//! A prototype of payments whose notes are encrypted under both an ECDH and an ML-KEM-1024
//! secret, in the transactions of NU9 as they are.
//!
//! It shows that wallets can add such a scheme without a change to consensus, and that a wallet
//! finds every payment by reading blocks, without a private query to a server. The key
//! derivation, the tag and the addresses are stand-ins. No wallet scheme has been chosen, and
//! this one must not be used.
use alloc::{collections::BTreeSet, vec, vec::Vec};
use core::slice;

use blake2b_simd::Params;
use chacha20poly1305::{ChaCha20Poly1305, KeyInit, aead::AeadInOut};
use libcrux_ml_kem::mlkem1024::{self, MlKem1024KeyPair, MlKem1024PublicKey};
use orchard::{
    Address, Note, Proof,
    bundle::{
        commitments::hash_ironwood_opaque_payload,
        opaque_payloads::{OPAQUE_PAYLOAD_LEN, OpaquePayload},
    },
    circuit::{
        LegacyLeaf, RecoveryTree,
        ironwood_joinsplit::{BonsaiJoinSplitKey, JoinSplitWitness},
    },
    keys::{FullViewingKey, OutgoingViewingKey, PreparedIncomingViewingKey, Scope, SpendingKey},
    note::{ExtractedNoteCommitment, NoteVersion, Nullifier, RandomSeed, Rho},
    note_encryption::{IronwoodDomain, JoinSplitOutput},
    value::NoteValue,
};
use rand::{CryptoRng, RngExt, SeedableRng, rngs::StdRng};
use zcash_note_encryption::{
    Domain, EphemeralKeyBytes, NotePlaintextBytes, OutPlaintextBytes, try_note_decryption,
};
use zcash_protocol::{TxId, value::Zatoshis};

use super::{
    super::{
        Envelope,
        ironwood_joinsplit::{
            Authorization, Effects, EncryptedJoinSplit, JoinSplit, JoinSplitKind, OutputRef,
        },
        pq_shielded::Verifier,
    },
    ironwood_joinsplit::{header, sent},
};
use crate::transaction::Transaction;

mod kemeleon;

const TAG_LEN: usize = 32;
const FEE: Zatoshis = Zatoshis::const_from_u64(800);
/// Each key encrypts one plaintext, as in note encryption.
const NONCE: [u8; 12] = [0; 12];

type Memo = [u8; 512];
type Tag = [u8; TAG_LEN];

fn hash<const L: usize>(personal: &[u8; 16], parts: &[&[u8]]) -> [u8; L] {
    let mut state = Params::new().hash_length(L).personal(personal).to_state();
    for part in parts {
        state.update(part);
    }
    state.finalize().as_bytes().try_into().unwrap()
}

fn seal<const C: usize>(key: &[u8; 32], plaintext: &[u8]) -> [u8; C] {
    let mut ciphertext = [0; C];
    let (body, tag) = ciphertext.split_at_mut(plaintext.len());
    body.copy_from_slice(plaintext);
    let cipher = ChaCha20Poly1305::new_from_slice(key).unwrap();
    let made = cipher.encrypt_inout_detached((&NONCE).into(), &[], body.into());
    tag.copy_from_slice(&made.unwrap());
    ciphertext
}

fn open<const P: usize>(key: &[u8; 32], ciphertext: &[u8]) -> Option<[u8; P]> {
    let (body, tag) = ciphertext.split_at(P);
    let mut plaintext: [u8; P] = body.try_into().unwrap();
    let cipher = ChaCha20Poly1305::new_from_slice(key).unwrap();
    let buffer = plaintext.as_mut_slice().into();
    cipher
        .decrypt_inout_detached((&NONCE).into(), &[], buffer, tag.try_into().unwrap())
        .ok()?;
    Some(plaintext)
}

/// The fields of an output that a compact block has, besides the note's ciphertext.
#[derive(Clone, Copy)]
struct Compact {
    cmx: ExtractedNoteCommitment,
    epk: [u8; 32],
}

impl Compact {
    fn of(output: &JoinSplitOutput) -> Self {
        Self {
            cmx: *output.cmx(),
            epk: output.ephemeral_key().0,
        }
    }

    /// The key of the note's ciphertext takes both secrets, and all of the payload.
    fn note_key(&self, ecdh: &[u8; 32], kem: &[u8; 32], payload: &OpaquePayload) -> [u8; 32] {
        let payload = hash_ironwood_opaque_payload(payload);
        let parts: [&[u8]; 5] = [
            ecdh,
            kem,
            &self.epk,
            &self.cmx.to_bytes(),
            payload.as_bytes(),
        ];
        hash(b"HybridTestNoteKy", &parts)
    }

    fn outgoing_key(
        &self,
        ovk: &OutgoingViewingKey,
        rho: Rho,
        payload: &OpaquePayload,
    ) -> [u8; 32] {
        let payload = hash_ironwood_opaque_payload(payload);
        let parts: [&[u8]; 5] = [
            ovk.as_ref(),
            &rho.to_bytes(),
            &self.epk,
            &self.cmx.to_bytes(),
            payload.as_bytes(),
        ];
        hash(b"HybridTestOutKey", &parts)
    }

    /// A tag that the recipient can compute without the ML-KEM ciphertext, so that it need not
    /// download the ciphertexts of others. A real scheme must also weigh that this one tells
    /// who can break ECDH, and knows an address, which outputs paid it.
    fn tag(&self, ecdh: &[u8; 32]) -> Tag {
        hash(
            b"HybridTestTag___",
            &[ecdh, &self.epk, &self.cmx.to_bytes()],
        )
    }

    fn received_ecdh(&self, ivk: &PreparedIncomingViewingKey) -> Option<[u8; 32]> {
        let epk = EphemeralKeyBytes(self.epk);
        let point = IronwoodDomain::prepare_epk(IronwoodDomain::epk(&epk)?);
        let agreed = IronwoodDomain::ka_agree_dec(ivk, &point);
        IronwoodDomain::kdf(agreed, &epk).as_bytes().try_into().ok()
    }

    /// Whether `note` is the one that the output commits to, encrypted with the randomness it
    /// must be encrypted with.
    fn is_of(&self, note: &Note) -> bool {
        let esk = IronwoodDomain::derive_esk(note).unwrap();
        let epk = IronwoodDomain::epk_bytes(&IronwoodDomain::ka_derive_public(note, &esk));
        IronwoodDomain::cmstar(note) == self.cmx && epk.0 == self.epk
    }
}

/// What a sender needs to pay a wallet.
#[derive(Clone)]
struct HybridAddress {
    address: Address,
    kem: MlKem1024PublicKey,
}

/// Encrypts `note` to the holder of both keys of `to`, for the fields that NU9 already has.
fn deliver(
    note: Note,
    memo: Memo,
    to: &HybridAddress,
    ovk: &OutgoingViewingKey,
    rng: &mut impl CryptoRng,
) -> (JoinSplitOutput, OpaquePayload) {
    let esk = IronwoodDomain::derive_esk(&note).unwrap();
    let epk = IronwoodDomain::epk_bytes(&IronwoodDomain::ka_derive_public(&note, &esk));
    let fields = Compact {
        cmx: note.commitment().into(),
        epk: epk.0,
    };
    let agreed = IronwoodDomain::ka_agree_enc(&esk, &IronwoodDomain::get_pk_d(&note));
    let ecdh = IronwoodDomain::kdf(agreed, &epk);
    let ecdh = ecdh.as_bytes().try_into().unwrap();

    let (ciphertext, kem) = mlkem1024::encapsulate(&to.kem, rng.random());
    let mut payload = kemeleon::encode(ciphertext.as_slice(), rng);
    payload.extend(fields.tag(ecdh));
    let payload = OpaquePayload::from_bytes(payload).unwrap();

    let note_key = fields.note_key(ecdh, &kem, &payload);
    let outgoing = [
        note.recipient().to_raw_address_bytes()[11..].to_vec(),
        note_key.to_vec(),
    ];
    let output = JoinSplitOutput::from_parts(
        fields.cmx,
        epk,
        seal(
            &note_key,
            &IronwoodDomain::note_plaintext_bytes(&note, &memo).0,
        ),
        seal(
            &fields.outgoing_key(ovk, note.rho(), &payload),
            &outgoing.concat(),
        ),
    );
    (output, payload)
}

fn split(payload: &OpaquePayload) -> (&[u8; kemeleon::ENCODED_LEN], Tag) {
    let (encoded, tag) = payload.as_bytes().split_at(kemeleon::ENCODED_LEN);
    (encoded.try_into().unwrap(), tag.try_into().unwrap())
}

/// Reads an output with the two keys of an address.
fn receive(
    ivk: &PreparedIncomingViewingKey,
    kem: &MlKem1024KeyPair,
    item: &OutputRef<'_>,
) -> Option<(Note, Memo)> {
    let fields = Compact::of(item.output);
    let ciphertext = kemeleon::decode(split(item.payload).0).into();
    let secret = mlkem1024::decapsulate(kem.private_key(), &ciphertext);
    let key = fields.note_key(&fields.received_ecdh(ivk)?, &secret, item.payload);
    let plaintext = NotePlaintextBytes(open(&key, item.output.enc_ciphertext())?);
    let domain = IronwoodDomain::for_rho(item.rho);
    let (note, _) = domain.parse_note_plaintext_without_memo_ivk(ivk, &plaintext.0)?;
    fields
        .is_of(&note)
        .then(|| (note, domain.extract_memo(&plaintext)))
}

/// Reads an output that the holder of `ovk` sent.
fn recover(ovk: &OutgoingViewingKey, item: &OutputRef<'_>) -> Option<(Note, Memo)> {
    let fields = Compact::of(item.output);
    let key = fields.outgoing_key(ovk, item.rho, item.payload);
    let outgoing = OutPlaintextBytes(open(&key, item.output.out_ciphertext())?);
    let to = IronwoodDomain::extract_pk_d(&outgoing)?;
    let key = outgoing.0[32..].try_into().unwrap();
    let plaintext = NotePlaintextBytes(open(key, item.output.enc_ciphertext())?);
    let domain = IronwoodDomain::for_rho(item.rho);
    let (note, _) = domain.parse_note_plaintext_without_memo_ovk(&to, &plaintext)?;
    fields
        .is_of(&note)
        .then(|| (note, domain.extract_memo(&plaintext)))
}

/// A wallet, which its spending key and the addresses it has given out restore.
struct Wallet {
    sk: SpendingKey,
    fvk: FullViewingKey,
    issued: Vec<(Scope, u32)>,
}

const EXTERNAL: Scope = Scope::External;
const CHANGE: (Scope, u32) = (Scope::Internal, 0);

impl Wallet {
    fn restore(sk: SpendingKey, issued: &[(Scope, u32)]) -> Self {
        Self {
            sk,
            fvk: FullViewingKey::from(&sk),
            issued: issued.to_vec(),
        }
    }

    /// The ML-KEM keys of an address have nothing in common with those of another.
    fn kem(&self, (scope, index): (Scope, u32)) -> MlKem1024KeyPair {
        let scope = [u8::from(scope == EXTERNAL)];
        let parts: [&[u8]; 3] = [self.sk.to_bytes(), &scope, &index.to_le_bytes()];
        mlkem1024::generate_key_pair(hash(b"HybridTestKemKey", &parts))
    }

    fn address(&self, (scope, index): (Scope, u32)) -> HybridAddress {
        HybridAddress {
            address: self.fvk.address_at(index, scope),
            kem: self.kem((scope, index)).public_key().clone(),
        }
    }

    fn ivk(&self, scope: Scope) -> PreparedIncomingViewingKey {
        PreparedIncomingViewingKey::new(&self.fvk.to_ivk(scope))
    }

    fn ovk(&self) -> OutgoingViewingKey {
        self.fvk.to_ovk(EXTERNAL)
    }

    fn receive(&self, item: &OutputRef<'_>) -> Option<(Note, Memo)> {
        let mut issued = self.issued.iter();
        issued.find_map(|at| receive(&self.ivk(at.0), &self.kem(*at), item))
    }
}

/// A payment found on the chain: its transaction, its position there, the note and its memo.
#[derive(Clone, Debug, PartialEq)]
struct Found {
    txid: TxId,
    position: usize,
    note: Note,
    memo: Memo,
}

/// The transactions of a block as a node sends them: their count and then their bytes.
fn block(transactions: &[Transaction]) -> Vec<u8> {
    let mut bytes = vec![u8::try_from(transactions.len()).unwrap()];
    for transaction in transactions {
        transaction.write(&mut bytes).unwrap();
    }
    bytes
}

fn read_transaction(bytes: &mut &[u8]) -> Transaction {
    Transaction::from_v7_envelope_with_pq_shielded(Envelope::read(bytes).unwrap()).unwrap()
}

fn read_block(mut bytes: &[u8]) -> Vec<Transaction> {
    let (count, rest) = bytes.split_first().unwrap();
    bytes = rest;
    let transactions = (0..*count).map(|_| read_transaction(&mut bytes)).collect();
    assert!(bytes.is_empty());
    transactions
}

fn outputs(transaction: &Transaction) -> impl Iterator<Item = (usize, OutputRef<'_>)> {
    let bundle = transaction.ironwood_joinsplits().unwrap();
    bundle.outputs().enumerate()
}

/// The complete scan: tries every output of every block with `read`.
fn scan(blocks: &[Vec<u8>], read: impl Fn(&OutputRef<'_>) -> Option<(Note, Memo)>) -> Vec<Found> {
    let mut found = vec![];
    for transaction in blocks.iter().flat_map(|block| read_block(block)) {
        let txid = transaction.txid();
        found.extend(outputs(&transaction).filter_map(|(position, item)| {
            let (note, memo) = read(&item)?;
            Some(Found {
                txid,
                position,
                note,
                memo,
            })
        }));
    }
    found
}

/// What a server can index of an output, taken from the chain as senders publish it.
struct Indexed {
    txid: TxId,
    position: usize,
    fields: Compact,
    tag: Tag,
}

fn index(blocks: &[Vec<u8>]) -> Vec<Indexed> {
    let mut entries = vec![];
    for transaction in blocks.iter().flat_map(|block| read_block(block)) {
        let txid = transaction.txid();
        entries.extend(outputs(&transaction).map(|(position, item)| Indexed {
            txid,
            position,
            fields: Compact::of(item.output),
            tag: split(item.payload).1,
        }));
    }
    entries
}

/// The scan that reads tags first. It asks `fetch` only for the transactions whose tags match,
/// and does not trust what it gets.
fn scan_tags(
    wallet: &Wallet,
    index: &[Indexed],
    mut fetch: impl FnMut(TxId) -> Vec<u8>,
) -> Vec<Found> {
    let ivks = [Scope::External, Scope::Internal].map(|scope| wallet.ivk(scope));
    let matches = index.iter().filter(|entry| {
        let mut shared = ivks.iter().map(|ivk| entry.fields.received_ecdh(ivk));
        shared.any(|ecdh| ecdh.is_some_and(|ecdh| entry.fields.tag(&ecdh) == entry.tag))
    });
    let mut found = vec![];
    for entry in matches {
        let transaction = read_transaction(&mut &fetch(entry.txid)[..]);
        if transaction.txid() != entry.txid {
            continue;
        }
        let (_, item) = outputs(&transaction).nth(entry.position).unwrap();
        if let Some((note, memo)) = wallet.receive(&item) {
            let (txid, position) = (entry.txid, entry.position);
            found.push(Found {
                txid,
                position,
                note,
                memo,
            });
        }
    }
    found
}

/// An output to make: a hybrid one, or one that a wallet of today makes.
#[allow(clippy::large_enum_variant)]
enum Pay {
    Hybrid(HybridAddress, u64),
    Today(Address, u64),
}

/// A payment with one JoinSplit for each of `records`, which has as many inputs as outputs. Its
/// inputs do not exist and bytes stand in for its proofs, which a scan does not read. The memo
/// of an output is its position.
fn pay(sender: &Wallet, records: Vec<Vec<Pay>>, rng: &mut StdRng) -> (Transaction, Vec<Note>) {
    let mut notes = vec![];
    let count = records.len();
    let encrypted = records.into_iter().enumerate().map(|(record, pays)| {
        let mut nullifiers = vec![];
        let (outputs, payloads) = pays
            .into_iter()
            .map(|pay| {
                let mut nullifier: [u8; 32] = rng.random();
                nullifier[31] &= 0x3f;
                let rho = Rho::from_bytes(&nullifier).unwrap();
                nullifiers.push(Nullifier::from_bytes(&nullifier).unwrap());
                let rseed = loop {
                    let rseed = RandomSeed::from_bytes(rng.random(), &rho);
                    if rseed.is_some().into() {
                        break rseed.unwrap();
                    }
                };
                let (Pay::Hybrid(HybridAddress { address, .. }, value)
                | Pay::Today(address, value)) = &pay;
                let value = NoteValue::from_raw(*value);
                let note = Note::from_parts(*address, value, rho, rseed, NoteVersion::V3).unwrap();
                let memo = [notes.len() as u8; 512];
                notes.push(note);
                match &pay {
                    Pay::Hybrid(to, _) => deliver(note, memo, to, &sender.ovk(), rng),
                    Pay::Today(..) => {
                        JoinSplitOutput::encrypt(Some(&sender.ovk()), note, memo, rng).unwrap()
                    }
                }
            })
            .unzip();
        // The first record pays the fee.
        let value_balance = if record == 0 { FEE } else { Zatoshis::ZERO }.into();
        let joinsplit = JoinSplit {
            nullifiers,
            value_balance,
            outputs,
        };
        EncryptedJoinSplit::new(joinsplit, payloads).unwrap()
    });
    let encrypted = encrypted.collect();
    let effects = Effects::new(header(), FEE, JoinSplitKind::Payment, encrypted).unwrap();
    let authorization = Authorization {
        anchor: [7; 32],
        proofs: vec![Proof::new(vec![1]); count],
        key_switch: None,
    };
    (sent(&effects.authorize(authorization).unwrap()), notes)
}

fn spending_key(byte: u8) -> SpendingKey {
    SpendingKey::from_bytes([byte; 32]).unwrap()
}

fn stranger(rng: &mut StdRng) -> HybridAddress {
    let sk = loop {
        let sk = SpendingKey::from_bytes(rng.random());
        if sk.is_some().into() {
            break sk.unwrap();
        }
    };
    Wallet::restore(sk, &[]).address((EXTERNAL, 0))
}

/// Restores two wallets from their keys, their addresses and the blocks alone.
#[test]
fn local_scans_find_every_payment() {
    let mut rng = StdRng::seed_from_u64(1);
    let rng = &mut rng;
    let [first, second, unused] = [0, 1, 2].map(|index| (EXTERNAL, index));
    let alice = Wallet::restore(spending_key(1), &[CHANGE]);
    let bob = Wallet::restore(spending_key(2), &[first, second, unused, CHANGE]);
    let to_bob = |at, value| Pay::Hybrid(bob.address(at), value);
    let change = |value| Pay::Hybrid(alice.address(CHANGE), value);

    // A payment with change and outputs without value, then one with two JoinSplits that pays
    // the address again, after an unrelated block, and pays another address twice.
    let empty = |rng: &mut StdRng| Pay::Hybrid(stranger(rng), 0);
    let record = vec![
        to_bob(first, 70),
        change(30),
        empty(rng),
        empty(rng),
        empty(rng),
    ];
    let (one, one_notes) = pay(&alice, vec![record], rng);
    let today = |rng: &mut StdRng, value| Pay::Today(stranger(rng).address, value);
    let unrelated = [(); 3].map(|()| {
        let record = vec![today(rng, 5), Pay::Hybrid(stranger(rng), 6)];
        pay(&Wallet::restore(spending_key(3), &[]), vec![record], rng).0
    });
    let classical = Pay::Today(bob.address(first).address, 11);
    let (old, old_notes) = pay(&alice, vec![vec![classical, today(rng, 0)]], rng);
    let five = vec![
        empty(rng),
        to_bob(second, 8),
        change(1),
        to_bob(second, 9),
        empty(rng),
    ];
    let two = vec![change(2), to_bob(first, 10)];
    let (last, last_notes) = pay(&alice, vec![five, two], rng);

    let blocks = [
        block(&[unrelated[0].clone(), one.clone()]),
        block(&[unrelated[1].clone()]),
        block(&[old.clone(), last.clone(), unrelated[2].clone()]),
        block(&[]),
    ];
    let expect = |of: &[(&Transaction, &[Note], &[usize])]| -> Vec<Found> {
        of.iter()
            .flat_map(|(transaction, notes, positions)| {
                positions.iter().map(|&position| Found {
                    txid: transaction.txid(),
                    position,
                    note: notes[position],
                    memo: [position as u8; 512],
                })
            })
            .collect()
    };
    let bobs = expect(&[(&one, &one_notes, &[0]), (&last, &last_notes, &[1, 3, 6])]);
    let alices = expect(&[(&one, &one_notes, &[1]), (&last, &last_notes, &[2, 5])]);

    let entries = index(&blocks);
    assert_eq!(entries.len(), 5 + 3 * 2 + 2 + 7);
    for (wallet, expected) in [(&bob, &bobs), (&alice, &alices)] {
        assert_eq!(&scan(&blocks, |item| wallet.receive(item)), expected);

        // Tags lead to the same payments, and to no transaction without one.
        let mut fetched = BTreeSet::new();
        let found = scan_tags(wallet, &entries, |txid| {
            fetched.insert(txid);
            let mut all = blocks.iter().flat_map(|block| read_block(block));
            let mut bytes = vec![];
            let transaction = all.find(|transaction| transaction.txid() == txid);
            transaction.unwrap().write(&mut bytes).unwrap();
            bytes
        });
        assert_eq!(&found, expected);
        assert_eq!(fetched, BTreeSet::from([one.txid(), last.txid()]));

        // A server that sends another transaction makes the wallet miss payments, not accept it.
        let mut bytes = vec![];
        old.write(&mut bytes).unwrap();
        assert!(scan_tags(wallet, &entries, |_| bytes.clone()).is_empty());
    }

    // A wallet that does not know it gave out the second address misses what that received.
    let forgetful = Wallet::restore(spending_key(2), &[first]);
    let found = scan(&blocks, |item| forgetful.receive(item));
    assert_eq!(found, [bobs[0].clone(), bobs[3].clone()]);

    // Payments that wallets make today arrive beside the hybrid ones.
    let ivk = bob.ivk(EXTERNAL);
    let found = scan(&blocks, |item| {
        let domain = IronwoodDomain::for_rho(item.rho);
        let (note, _, memo) = try_note_decryption(&domain, &ivk, item.output)?;
        Some((note, memo))
    });
    assert_eq!(found, expect(&[(&old, &old_notes, &[0])]));

    // The sender recovers each hybrid output, and nobody else does.
    let sent = scan(&blocks, |item| recover(&alice.ovk(), item));
    let all: [&[usize]; 2] = [&[0, 1, 2, 3, 4], &[0, 1, 2, 3, 4, 5, 6]];
    let expected = expect(&[(&one, &one_notes, all[0]), (&last, &last_notes, all[1])]);
    assert_eq!(sent, expected);
    assert!(scan(&blocks, |item| recover(&bob.ovk(), item)).is_empty());
}

/// Neither secret opens a note without the other, nor do both with any byte of the payload
/// changed.
#[test]
fn a_hybrid_note_needs_both_secrets() {
    let mut rng = StdRng::seed_from_u64(2);
    let [bob, other] = [2, 3].map(|byte| Wallet::restore(spending_key(byte), &[]));
    let [at, elsewhere] = [0, 1].map(|index| (EXTERNAL, index));
    let record = vec![
        Pay::Hybrid(bob.address(at), 7),
        Pay::Hybrid(stranger(&mut rng), 0),
    ];
    let (transaction, notes) = pay(&other, vec![record], &mut rng);
    let (_, item) = outputs(&transaction).next().unwrap();

    let right = (bob.ivk(EXTERNAL), bob.kem(at));
    let opened = Some((notes[0], [0; 512]));
    assert_eq!(receive(&right.0, &right.1, &item), opened);
    for wrong in [&other.ivk(EXTERNAL), &bob.ivk(Scope::Internal)] {
        assert_eq!(receive(wrong, &right.1, &item), None);
    }
    for wrong in [&other.kem(at), &bob.kem(elsewhere)] {
        assert_eq!(receive(&right.0, wrong, &item), None);
    }
    let domain = IronwoodDomain::for_rho(item.rho);
    assert!(try_note_decryption(&domain, &right.0, item.output).is_none());

    for position in [0, 383, 384, 1919, 1920, OPAQUE_PAYLOAD_LEN - 1] {
        let mut changed = item.payload.as_bytes().to_vec();
        changed[position] ^= 1;
        let payload = &OpaquePayload::from_bytes(changed).unwrap();
        assert_eq!(
            receive(&right.0, &right.1, &OutputRef { payload, ..item }),
            None
        );
        assert_eq!(recover(&other.ovk(), &OutputRef { payload, ..item }), None);
    }
}

/// How many of the 11-bit coefficients at the start of a payload are values that two residues
/// compress to. Random bytes have about 641 of 1,024, and a raw ciphertext about 788.
fn popular_coefficients(payload: &[u8]) -> usize {
    let mut residues = [0; 2048];
    for residue in 0..3329usize {
        residues[((residue * 2048 + 3329 / 2) / 3329) % 2048] += 1;
    }
    let bit = |i: usize| usize::from(payload[i / 8] >> (i % 8) & 1);
    (0..1024)
        .map(|n| (0..11).map(|i| bit(n * 11 + i) << i).sum::<usize>())
        .filter(|coefficient| residues[*coefficient] == 2)
        .count()
}

/// The test that tells a raw ciphertext from random bytes does not tell a hybrid payload from
/// the filler of today. Nor does the first byte of a block, which would be small if the block
/// held a number below a power of the modulus.
#[test]
fn hybrid_payloads_look_like_filler() {
    const COUNT: usize = 64;
    let mut rng = StdRng::seed_from_u64(3);
    let sender = Wallet::restore(spending_key(1), &[]);
    let to = Wallet::restore(spending_key(2), &[]).address((EXTERNAL, 0));
    let (mut popular, mut leading) = ([0; 2], [0; 2]);
    for _ in 0..COUNT {
        let record = vec![Pay::Hybrid(to.clone(), 1), Pay::Today(to.address, 1)];
        let (transaction, _) = pay(&sender, vec![record], &mut rng);
        for (kind, item) in outputs(&transaction) {
            let payload = item.payload.as_bytes();
            popular[kind] += popular_coefficients(payload);
            let blocks = payload[..kemeleon::ENCODED_LEN].chunks(384);
            leading[kind] += blocks.map(|block| usize::from(block[0])).sum::<usize>();
        }
    }
    for kind in [0, 1] {
        // The standard deviations of these means are below 2 and about 4.
        let popular = popular[kind] as f64 / COUNT as f64;
        assert!((popular - 640.5).abs() < 10.0, "{kind}: {popular}");
        let leading = leading[kind] as f64 / (5 * COUNT) as f64;
        assert!((leading - 127.5).abs() < 20.0, "{kind}: {leading}");
    }
}

#[test]
fn kemeleon_round_trips_and_matches_an_independent_decoder() {
    let mut rng = StdRng::seed_from_u64(4);
    let kem = Wallet::restore(spending_key(2), &[]).kem((EXTERNAL, 0));
    for _ in 0..16 {
        let (ciphertext, _) = mlkem1024::encapsulate(kem.public_key(), rng.random());
        let [one, two] = [(); 2].map(|()| kemeleon::encode(ciphertext.as_slice(), &mut rng));
        assert_ne!(one, two);
        for encoded in [one, two] {
            let decoded = kemeleon::decode(&encoded.try_into().unwrap());
            assert_eq!(&decoded, ciphertext.as_slice());
        }
    }

    // Computed with Python's integers and `hashlib.blake2b`, not with this code.
    let encoded = core::array::from_fn(|i| ((i * i + 7 * i + 3) * (i / 256 + 1)) as u8);
    let decoded = Params::new()
        .hash_length(32)
        .hash(&kemeleon::decode(&encoded));
    assert_eq!(
        decoded.to_hex().as_str(),
        "067cd4837a78061d443f00945cd1cc48f46c6ca0d779aacf43a114e0d15ff473"
    );
}

/// Proves a hybrid payment, finds it in its block and spends it, with the circuit and the
/// verifying key that payments of today use.
#[test]
#[cfg_attr(debug_assertions, ignore = "proof generation requires --release")]
fn a_proved_hybrid_payment_is_received_and_spent() {
    let mut rng = StdRng::seed_from_u64(5);
    let at = (EXTERNAL, 0);
    let [alice, bob] = [1, 2].map(|byte| Wallet::restore(spending_key(byte), &[at, CHANGE]));
    let key = BonsaiJoinSplitKey::<2>::new().unwrap();

    let mut prove = |sender: &Wallet, notes: [Note; 2], to: &Wallet, values: [u64; 2]| {
        let leaves = notes.each_ref().map(LegacyLeaf::from);
        let tree = RecoveryTree::build(leaves).unwrap();
        let inputs = [0, 1].map(|i| (notes[i], tree.path(i as u32, leaves[i]).unwrap()));
        let to = [to.address(at), sender.address(CHANGE)];
        let outputs = [0, 1].map(|i| (to[i].address, NoteValue::from_raw(values[i])));
        let anchor = tree.anchor();
        let witness =
            JoinSplitWitness::<2>::new(sender.fvk.clone(), anchor, inputs, outputs, &mut rng)
                .unwrap();
        let (outputs, payloads) = (witness.output_notes().iter().zip(&to))
            .map(|(note, to)| deliver(*note, [9; 512], to, &sender.ovk(), &mut rng))
            .unzip();
        let joinsplit = JoinSplit {
            nullifiers: witness.nullifiers().to_vec(),
            value_balance: FEE.into(),
            outputs,
        };
        let encrypted = vec![EncryptedJoinSplit::new(joinsplit, payloads).unwrap()];
        let effects = Effects::new(header(), FEE, JoinSplitKind::Payment, encrypted).unwrap();
        let proof = key
            .prove_with_spending_key(&sender.sk, &witness, effects.sighash(), 0)
            .unwrap();
        let authorization = Authorization {
            anchor: anchor.to_bytes(),
            proofs: vec![proof],
            key_switch: None,
        };
        sent(&effects.authorize(authorization).unwrap())
    };

    let coins = [1, 2].map(|seed| {
        let rho = Rho::from_bytes(&[seed; 32]).unwrap();
        let rseed = RandomSeed::from_bytes([seed; 32], &rho).unwrap();
        let to = alice.address(at).address;
        Note::from_parts(to, NoteValue::from_raw(5000), rho, rseed, NoteVersion::V3).unwrap()
    });
    let payment = prove(&alice, coins, &bob, [6000, 3200]);
    let chain = [block(slice::from_ref(&payment))];
    let read = |wallet: &Wallet, chain: &[Vec<u8>]| {
        let found = scan(chain, |item| wallet.receive(item));
        let [found] = <[Found; 1]>::try_from(found).unwrap();
        found.note
    };
    let [received, change] = [&bob, &alice].map(|wallet| read(wallet, &chain));
    assert_eq!(received.value().inner(), 6000);
    assert_eq!(change.value().inner(), 3200);

    // Bob spends what he found together with another note of his.
    let other = {
        let rho = Rho::from_bytes(&[3; 32]).unwrap();
        let rseed = RandomSeed::from_bytes([3; 32], &rho).unwrap();
        let to = bob.address(at).address;
        Note::from_parts(to, NoteValue::from_raw(800), rho, rseed, NoteVersion::V3).unwrap()
    };
    let spend = prove(&bob, [received, other], &alice, [4000, 2000]);
    let chain = [block(slice::from_ref(&spend))];
    let found = [&alice, &bob].map(|wallet| read(wallet, &chain).value().inner());
    assert_eq!(found, [4000, 2000]);

    let two = key.into_verifier();
    for transaction in [&payment, &spend] {
        let two = Some(&two);
        assert!(transaction.verify_pq_shielded(Verifier::IronwoodPayment { two, five: None }));
    }
}
