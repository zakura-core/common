//! The whole payment statement: random claims that are true or false in one place, and lies
//! about what the circuit assigns.

use std::{collections::BTreeMap, string::String, vec, vec::Vec};

use hinoki::AdviceTrace;
use proptest::prelude::*;
use zpq_blake2_144 as bonsai;

use super::{
    super::super::{
        SIGHASH_WORD_BYTES, SIGHASH_WORDS,
        tests::{
            claim::{
                Claim, Edit, Shape, Told, arb_edit, arb_shape, edit_public, follow_cells,
                prf_expand,
            },
            wallet::{SIGHASH, Wallet, bonsai_authorization},
        },
    },
    tests::{five_note_key, two_note_key},
    *,
};
use crate::{
    backend::{
        ff::{FromUniformBytes, PrimeField},
        halo2_gadgets::utilities::hinoki::blake2b::binary::CapturedHash,
        pasta_curves::pallas::Scalar,
    },
    hardware_wallet::{CONTEXT, QK_RIVK_DOMAIN, payment_message},
    keys::Scope,
    pq_shielded::statements::{Follow, Judged, Lies, Statement, accepting},
};

/// The calls before those of the notes: `ask`, `nk` and `rivk_ext` from `sk`, `rivk_ext`
/// from `qk`, and the internal `rivk`.
const KEY_CALLS: usize = 5;

/// Who authorizes a payment, and what is wrong with it.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Authority {
    /// The spending key that the addresses derive from.
    SpendingKey,
    /// Another spending key.
    OtherSpendingKey,
    /// A signature by the key of the addresses, over a range of input positions.
    Signature(Range<u16>),
    /// That signature with one bit changed, in this byte modulo its length.
    BrokenSignature(usize),
    /// A signature by another key, over every input.
    OtherSigner,
    /// The field circuit hashes another `qk` than that of the signer.
    OtherQk,
}

fn arb_authority() -> impl Strategy<Value = Authority> {
    prop_oneof![
        4 => Just(Authority::SpendingKey),
        1 => Just(Authority::OtherSpendingKey),
        4 => Just(Authority::Signature(0..u16::MAX)),
        // The payment's first input is input 3 of its transaction.
        2 => (0..12u16, 0..12u16).prop_map(|(start, end)| Authority::Signature(start..end)),
        1 => any::<usize>().prop_map(Authority::BrokenSignature),
        1 => Just(Authority::OtherSigner),
        1 => Just(Authority::OtherQk),
    ]
}

/// The position of the first input in its transaction.
const FIRST_INPUT: u16 = 3;

/// The cells that say what a payment claims.
struct Cells<const N: usize> {
    hashes: Vec<CapturedHash>,
    leaves: [[hinoki::CellAddress; 2]; N],
}

impl<const N: usize> Cells<N> {
    fn new() -> Self {
        let circuit = BonsaiPayment::<N>::unknown();
        let config = BonsaiPayment::<N>::configure(&mut ConstraintSystem::default());
        let lengths = preimages::payment_lengths(N);
        let k = const { payment_row_log(N) };
        let layout = Layout::<N>::discover(k, &circuit, &config, Some(&lengths)).unwrap();
        Self {
            hashes: layout.hashes,
            leaves: layout.leaves,
        }
    }

    fn preimages(&self, trace: &AdviceTrace) -> Vec<Vec<u8>> {
        crate::pq_shielded::statements::preimages(trace, &self.hashes)
    }
}

/// A payment and what it takes to judge it.
struct Payment<'a, const N: usize> {
    cells: &'a Cells<N>,
    shape: Shape,
    /// The viewing key that the notes are under, which an edit of the claim keeps.
    owner: FullViewingKey,
    sk: [u8; KEY_BYTES],
    qk: [u8; KEY_BYTES],
    circuit: BonsaiPayment<N>,
    by_sk: bool,
    authorization: BonsaiAuthorization,
    claim: Claim<N, N>,
    inputs: Vec<bool>,
    edit: Edit,
}

impl<'c, const N: usize> Payment<'c, N> {
    fn new(
        key: &BonsaiJoinSplitKey<N>,
        cells: &'c Cells<N>,
        shape: &Shape,
        edit: Edit,
        authority: &Authority,
    ) -> Self {
        let (wallet, sk) = match authority {
            Authority::SpendingKey => {
                let wallet = Wallet::new();
                let sk = wallet.sk;
                (wallet, Some(sk))
            }
            Authority::OtherSpendingKey => {
                let sk = SpendingKey::from_bytes([7; KEY_BYTES]).unwrap();
                (Wallet::new(), Some(sk))
            }
            _ => (Wallet::with_bonsai_key().0, None),
        };
        let mut authorization = match authority {
            Authority::SpendingKey | Authority::OtherSpendingKey => NO_SIGNATURE,
            Authority::Signature(inputs) => bonsai_authorization(&wallet.sk, inputs.clone()),
            Authority::OtherSigner => {
                let thief = SpendingKey::from_bytes([7; KEY_BYTES]).unwrap();
                bonsai_authorization(&thief, 0..u16::MAX)
            }
            Authority::BrokenSignature(_) | Authority::OtherQk => {
                bonsai_authorization(&wallet.sk, 0..u16::MAX)
            }
        };
        let mut qk = bonsai_qk(&authorization.public_key);
        match authority {
            Authority::BrokenSignature(byte) => {
                authorization.signature[byte % SIGNATURE_BYTES] ^= 1;
            }
            // The addresses still commit to the key of the wallet.
            Authority::OtherSigner => qk = wallet_qk(&wallet),
            Authority::OtherQk => qk[0] ^= 1,
            _ => {}
        }

        let claim = Claim::<N, N>::new(&wallet.fvk, shape, edit);
        let by_sk = sk.is_some();
        let sk = sk.map_or(NO_SPENDING_KEY, |sk| *sk.to_bytes());
        // Only the lengths of the preimages matter. Their bits follow the cells.
        let blank: Vec<_> = (preimages::payment_lengths(N).into_iter())
            .map(|length| vec![0; length])
            .collect();
        let signature = signature::witness(&authorization, by_sk, &SIGHASH, FIRST_INPUT);
        let inputs = (key.recipe).witness_inputs(&claim.paths, &blank, &signature);
        let notes = Claim::<N, N>::new(&wallet.fvk, shape, edit).notes;
        Self {
            cells,
            shape: shape.clone(),
            owner: wallet.fvk,
            sk,
            qk,
            circuit: BonsaiPayment::new(&claim.fvk, by_sk, sk, qk, notes),
            by_sk,
            authorization,
            claim,
            inputs: inputs.unwrap(),
            edit,
        }
    }

    fn statement<'a>(
        &'a self,
        key: &'a BonsaiJoinSplitKey<N>,
    ) -> Statement<'a, BonsaiPayment<N>, &'a Self> {
        Statement {
            key: &key.key,
            row_log: payment_row_log(N),
            circuit: &self.circuit,
            instance: self.instance(),
            inputs: self.inputs.clone(),
            follow: self,
        }
    }

    fn instance(&self) -> Vec<Vec<Fp>> {
        let mut sighash: Vec<_> = (SIGHASH.as_chunks::<SIGHASH_WORD_BYTES>().0.iter())
            .map(|word| Fp::from_u128(u128::from_le_bytes(*word)))
            .collect();
        sighash.push(Fp::from(u64::from(FIRST_INPUT)));
        self.claim.instance(&sighash)
    }

    fn told<'a>(
        &'a self,
        calls: &'a [Vec<u8>],
        instance: &'a [Vec<Fp>],
        scopes: Option<&'a [Scope; N]>,
    ) -> Told<'a, N, N> {
        Told {
            internal_rivk: &calls[KEY_CALLS - 1],
            notes: &calls[KEY_CALLS..],
            paths: &self.claim.paths,
            scopes,
            instance,
        }
    }

    /// Whether the payment is what its public inputs say, and somebody who may spend its
    /// inputs authorized it. If `as_told`, that has to be under the scopes and in the way
    /// that the witness names. A lie can change those, and then either way will do.
    fn holds(&self, calls: &[Vec<u8>], instance: &[Vec<Fp>], as_told: bool) -> Result<(), String> {
        let scopes = as_told.then_some(&self.claim.scopes);
        let keys = self.told(calls, instance, scopes).holds()?;
        let from_sk = self.spends_with_sk(calls, &keys);
        let signed = self.signs(calls, instance, &keys);
        match (as_told, self.by_sk) {
            (true, true) => from_sk,
            (true, false) => signed,
            (false, _) => from_sk.or(signed),
        }
    }

    fn spends_with_sk(&self, calls: &[Vec<u8>], keys: &[u8; 96]) -> Result<(), String> {
        let sk = &calls[0][..KEY_BYTES];
        // The leading bytes of `ask`, `nk` and `rivk`, by the protocol specification.
        for (call, domain) in calls[..3].iter().zip([0x06, 0x07, 0x08]) {
            if *call != [sk, &[domain]].concat() {
                return Err("the keys derive from different spending keys".into());
            }
        }
        let sk: Option<SpendingKey> =
            SpendingKey::from_bytes(sk.try_into().expect("32 bytes")).into();
        let sk = sk.ok_or("an invalid spending key")?;
        if FullViewingKey::from(&sk).to_bytes() != *keys {
            return Err("the inputs are not at addresses of the spending key".into());
        }
        Ok(())
    }

    fn signs(
        &self,
        calls: &[Vec<u8>],
        instance: &[Vec<Fp>],
        keys: &[u8; 96],
    ) -> Result<(), String> {
        let (ak_nk, rivk) = keys.split_at(2 * KEY_BYTES);
        let BonsaiAuthorization {
            public_key,
            inputs,
            signature,
        } = &self.authorization;
        let from_qk = Scalar::from_uniform_bytes(&prf_expand(&calls[3]));
        if calls[3] != [&bonsai_qk(public_key), &[QK_RIVK_DOMAIN][..], ak_nk].concat()
            || rivk != from_qk.to_repr()
        {
            return Err("the inputs do not commit to the signer".into());
        }
        let public = &instance[SIGHASH_COLUMN];
        let mut sighash = [0; SIGHASH_BYTES];
        for (word, field) in (sighash.chunks_exact_mut(SIGHASH_WORD_BYTES)).zip(public) {
            word.copy_from_slice(&field.to_repr()[..SIGHASH_WORD_BYTES]);
        }
        let first = public[SIGHASH_WORDS].to_repr();
        let first = u32::from(u16::from_le_bytes([first[0], first[1]]));
        if u32::from(inputs.start) > first || first + N as u32 > u32::from(inputs.end) {
            return Err("the signature does not cover every input".into());
        }
        let message = payment_message(&sighash, inputs);
        if !bonsai::verify(public_key, &message, CONTEXT, signature) {
            return Err("the signature is not valid".into());
        }
        Ok(())
    }
}

impl<const N: usize> Follow<BonsaiPayment<N>> for &Payment<'_, N> {
    fn circuit(&self, trace: &AdviceTrace) -> Option<BonsaiPayment<N>> {
        let leaves =
            (self.cells.leaves).map(|leaf| leaf.map(|cell| trace.value(cell).expect("a leaf")));
        let claim = || Claim::new(&self.owner, &self.shape, self.edit);
        let notes = follow_cells(claim, trace.instance(), &leaves)?;
        let Payment { by_sk, sk, qk, .. } = **self;
        Some(BonsaiPayment::new(&self.claim.fvk, by_sk, sk, qk, notes))
    }

    fn instance(&self, trace: &AdviceTrace, instance: &mut [Vec<Fp>]) {
        let calls = self.cells.preimages(trace);
        let balance = self.told(&calls, instance, None).balance();
        *instance[2].last_mut().unwrap() = balance;
        edit_public(self.edit, instance);
    }
}

fn wallet_qk(wallet: &Wallet) -> [u8; KEY_BYTES] {
    bonsai_qk(&bonsai_authorization(&wallet.sk, 0..1).public_key)
}

/// The constraints take a claim exactly if it is true.
fn agrees<const N: usize>(
    key: &BonsaiJoinSplitKey<N>,
    cells: &Cells<N>,
    shape: &Shape,
    edit: Edit,
    authority: &Authority,
) -> Result<(), TestCaseError> {
    let payment = Payment::new(key, cells, shape, edit, authority);
    let Judged { verdict, witness } = payment.statement(key).judge(None);
    let (trace, instance) = witness.expect("every value is assigned");
    let calls = cells.preimages(&trace);
    let holds = payment.holds(&calls, &instance, true);
    prop_assert_eq!(
        verdict.is_ok(),
        holds.is_ok(),
        "the constraints: {:?}, the claim: {:?}",
        verdict,
        holds
    );
    Ok(())
}

fn cases(default: u32) -> ProptestConfig {
    let cases = std::env::var("PQ_STATEMENT_CASES").map_or(default, |cases| {
        cases.parse().expect("PQ_STATEMENT_CASES is a number")
    });
    ProptestConfig::with_cases(cases)
}

fn agrees_on_random_payments<const N: usize>(key: &BonsaiJoinSplitKey<N>, count: u32) {
    let cells = Cells::<N>::new();
    let config = ProptestConfig {
        failure_persistence: None,
        // A case takes a fifth of a second, so shrinking has to end early.
        max_shrink_iters: 64,
        ..cases(count)
    };
    let mut runner = proptest::test_runner::TestRunner::new_with_rng(
        config,
        proptest::test_runner::TestRng::deterministic_rng(
            proptest::test_runner::RngAlgorithm::ChaCha,
        ),
    );
    let strategy = (arb_shape(N, N), arb_edit(), arb_authority());
    runner
        .run(&strategy, |(shape, edit, authority)| {
            agrees(key, &cells, &shape, edit, &authority)
        })
        .unwrap();
}

#[test]
fn the_constraints_take_a_payment_of_two_notes_exactly_if_it_is_true() {
    agrees_on_random_payments(two_note_key(), 192);
}

#[test]
fn the_constraints_take_a_payment_of_five_notes_exactly_if_it_is_true() {
    agrees_on_random_payments(five_note_key(), 96);
}

/// Lies about what a payment assigns, and checks that what the constraints accept is true.
fn sweep<const N: usize>(
    key: &BonsaiJoinSplitKey<N>,
    authority: &Authority,
    lies: usize,
) -> BTreeMap<String, Lies> {
    let cells = Cells::<N>::new();
    let mut inputs = vec![0; N];
    // An input with a value of each scope, and one without.
    inputs[0] = 9;
    if N > 2 {
        inputs[1] = 5;
    }
    let shape = Shape {
        seed: 1,
        inputs,
        outputs: vec![3; N],
    };
    let payment = Payment::new(key, &cells, &shape, Edit::Nothing, authority);
    payment.statement(key).sweep(lies, |site, trace, instance| {
        let calls = cells.preimages(trace);
        if let Err(error) = payment.holds(&calls, instance, false) {
            panic!("the constraints accept a false payment, by a lie about {site}: {error}");
        }
    })
}

#[test]
fn a_signed_payment_accepts_only_lies_that_leave_it_true() {
    let sweep = sweep(two_note_key(), &Authority::Signature(0..u16::MAX), 16);
    // The seed of a note that is not in the tree, and the recipient of an output.
    assert_eq!(accepting(&sweep), ["preimage nibble"]);
}

#[test]
fn a_payment_by_a_spending_key_accepts_only_lies_that_leave_it_true() {
    let sweep = sweep(two_note_key(), &Authority::SpendingKey, 16);
    // The seed of a note that is not in the tree, and the recipient of an output.
    assert_eq!(accepting(&sweep), ["preimage nibble"]);
}
