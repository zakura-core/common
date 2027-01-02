//! Manual timing harness: real 2x2 and 5x5 Ironwood payments, authorized by a Bonsai
//! signature, proved as a wallet does and verified as a node does.
//!
//! ```text
//! RAYON_NUM_THREADS=4 cargo test --release -p zakura-orchard \
//!     --features pq-shielded-proofs --test ironwood_payment_timings \
//!     -- --ignored --nocapture
//! ```
//!
//! `PAYMENT_TIMING_PROOFS` sets how many proofs of each payment are timed, 4 by default.
//!
//! Each sample is a line with `payment-timing` and a JSON object. `scripts/payment_timings.py`
//! compares the samples of two builds. It copies this file onto the older revision, so the
//! file uses only the public API and nothing else of the crate's tests.

use std::{array, env, time::Instant};

use orchard::{
    Note, NoteVersion,
    circuit::{
        LegacyLeaf, RecoveryTree,
        ironwood_joinsplit::{BonsaiAuthorization, BonsaiJoinSplitKey, JoinSplitWitness},
    },
    hardware_wallet::{BONSAI_V2, DeviceSecrets, bonsai_viewing_key, payment_message},
    keys::{Diversifier, FullViewingKey, Scope, SpendingKey},
    note::{RandomSeed, Rho},
    value::NoteValue,
};
use rand::{SeedableRng, rngs::StdRng};
use rayon::prelude::*;
use zpq_blake2_144::{KeyMode, SigningKey};

const VERIFICATIONS_PER_PROOF: usize = 5;
/// Payments verified at once, as a node does with those of a block: two for each of 4 threads.
/// `scripts/payment_timings.py` has this number too.
const TOGETHER: usize = 8;
const SIGHASH: [u8; 32] = [5; 32];

/// A payment that spends `N` notes of nonzero value into `N` notes of nonzero value, and the
/// signature that authorizes it.
fn payment<const N: usize>() -> (JoinSplitWitness<N>, BonsaiAuthorization) {
    let mut rng = StdRng::seed_from_u64(1);
    let sk = SpendingKey::from_bytes([7; 32]).unwrap();
    let mut secrets = DeviceSecrets::derive(&sk);
    let signer = SigningKey::from_seed(
        KeyMode::Regular,
        &mut secrets.bonsai_secret,
        secrets.bonsai_public_seed,
    );
    let fvk = bonsai_viewing_key(&FullViewingKey::from(&sk), &signer.public_key()).unwrap();
    let address = fvk.address(Diversifier::from_bytes([1; 11]), Scope::External);

    let notes: [Note; N] = array::from_fn(|index| {
        let byte = index as u8 + 1;
        let rho = Rho::from_bytes(&[byte; 32]).unwrap();
        let rseed = RandomSeed::from_bytes([byte; 32], &rho).unwrap();
        let value = NoteValue::from_raw(10 + index as u64);
        Note::from_parts(address, value, rho, rseed, NoteVersion::V3).unwrap()
    });
    let leaves = notes.each_ref().map(LegacyLeaf::from);
    let tree = RecoveryTree::build(leaves).unwrap();
    let inputs = array::from_fn(|index| {
        let path = tree.path(index as u32, leaves[index]).unwrap();
        (notes[index], path)
    });
    let outputs = array::from_fn(|index| (address, NoteValue::from_raw(9 + index as u64)));
    let witness =
        JoinSplitWitness::new(fvk, None, tree.anchor(), inputs, outputs, &mut rng).unwrap();

    let signed = 0..N as u16;
    let message = payment_message(&SIGHASH, &signed);
    let authorization = BonsaiAuthorization {
        public_key: signer.public_key(),
        signature: signer.sign(&message, BONSAI_V2.context).unwrap(),
        inputs: signed,
    };
    (witness, authorization)
}

fn report(notes: usize, operation: &str, start: Instant, bytes: usize) {
    let ms = start.elapsed().as_secs_f64() * 1e3;
    println!(
        "payment-timing {{\"notes\":{notes},\"operation\":\"{operation}\",\"ms\":{ms:.4},\"bytes\":{bytes}}}"
    );
}

fn measure<const N: usize>(proofs: usize) {
    let key = BonsaiJoinSplitKey::<N>::new().unwrap();
    let (witness, authorization) = payment::<N>();
    let instance = witness.instance(SIGHASH);
    let prove = || key.prove(&authorization, &witness, SIGHASH, 0).unwrap();

    // The first proof takes about 1% longer. When only one is timed, a warm-up would double
    // the time of the run.
    if proofs > 1 {
        prove();
    }
    let proofs: Vec<_> = (0..proofs)
        .map(|_| {
            let start = Instant::now();
            let proof = prove();
            report(N, "prove", start, proof.as_ref().len());
            proof
        })
        .collect();

    // A node keeps only the verifier, which is faster than verifying with the full key.
    let verifier = key.into_verifier();
    assert!(verifier.verify(&instance, 0, &proofs[0]));
    for _ in 0..VERIFICATIONS_PER_PROOF {
        for proof in &proofs {
            let start = Instant::now();
            let valid = verifier.verify(&instance, 0, proof);
            report(N, "verify", start, proof.as_ref().len());
            assert!(valid);
        }
    }
    if rayon::current_num_threads() > 1 {
        let start = Instant::now();
        let valid = (0..TOGETHER)
            .into_par_iter()
            .all(|index| verifier.verify(&instance, 0, &proofs[index % proofs.len()]));
        report(N, "verify-together", start, proofs[0].as_ref().len());
        assert!(valid);
    }
}

#[test]
#[ignore = "manual timing harness; see the module docs"]
fn ironwood_payment_timings() {
    let proofs = env::var("PAYMENT_TIMING_PROOFS").map_or(4, |proofs| proofs.parse().unwrap());
    assert!(proofs > 0);
    measure::<2>(proofs);
    measure::<5>(proofs);
}
