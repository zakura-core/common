//! Synthetic inputs for the Payment and reference Recovery provers.

use alloc::{string::String, vec::Vec};

use rand::{CryptoRng, RngExt, SeedableRng};
use zpq_blake2_144::{KeyMode, SigningKey};

use super::{
    BonsaiAuthorization, BonsaiJoinSplitKey, FullViewingKey, IronwoodJoinSplit, JoinSplitWitness,
    LegacyLeaf, Note, NoteValue, Nullifier, RecoveryTree, Rho, Scope, SpendingKey, Value,
    proof::RecoveryKey,
};
use crate::{
    NoteVersion,
    hardware_wallet::{CONTEXT, DeviceSecrets, bonsai_viewing_key, payment_message},
    keys::Diversifier,
};

/// Domain for version one of the reference JS2 note and address randomness.
const JS2_RECIPE: &[u8] = b"hinoki-trace/js2/synthetic/v1";
/// Domain for the Payment fixture. Both authorization modes draw the same randomness.
const PAYMENT_RECIPE: &[u8] = b"hinoki-trace/payment/synthetic/v1";
/// Face values of the two- and five-note fixtures' inputs in transaction order.
const SPENT: [u64; 5] = [47, 31, 23, 17, 13];
/// Face values of their outputs. Both arities leave a positive value balance.
const CREATED: [u64; 5] = [53, 19, 21, 16, 11];
/// The synthetic transaction has one JoinSplit, at the start of its inputs.
const FIRST_INPUT: u16 = 0;

/// How the synthetic Payment authorizes its inputs.
#[derive(Debug)]
pub enum TracePaymentAuthorization {
    /// Prove with the wallet's spending key.
    SpendingKey,
    /// Prove with a Bonsai signature over the transaction digest and input range.
    Bonsai,
}

pub(in super::super) fn seeded_rng<R: SeedableRng<Seed = [u8; 32]>>(
    recipe: &[u8],
    case: usize,
) -> Result<R, &'static str> {
    let case = u64::try_from(case).map_err(|_| "synthetic case index exceeds u64")?;
    let seed = blake2s_simd::State::new()
        .update(recipe)
        .update(&case.to_le_bytes())
        .finalize();
    Ok(R::from_seed(*seed.as_array()))
}

/// Builds an Ironwood JoinSplit with populated inputs under alternating address scopes.
pub(in super::super) fn synthetic_witness<const N: usize, const M: usize>(
    fvk: FullViewingKey,
    spent: [u64; N],
    created: [u64; M],
    rng: &mut impl CryptoRng,
) -> Result<JoinSplitWitness<N, M>, String> {
    let scopes = [Scope::External, Scope::Internal];
    let notes: [Note; N] = core::array::from_fn(|slot| {
        let recipient = fvk.address(
            Diversifier::from_bytes(rng.random()),
            scopes[slot % scopes.len()],
        );
        let rho = Rho::from_nf_old(Nullifier::dummy(rng));
        Note::new(
            recipient,
            NoteValue::from_raw(spent[slot]),
            rho,
            NoteVersion::V3,
            &mut *rng,
        )
    });
    let leaves = notes.each_ref().map(LegacyLeaf::from);
    let tree = RecoveryTree::build(leaves).ok_or("synthetic Ironwood tree construction failed")?;
    let inputs = core::array::from_fn(|slot| {
        let path = tree
            .path(slot as u32, leaves[slot])
            .expect("the tree contains each inserted note");
        (notes[slot], path)
    });
    let outputs = created.map(|value| {
        let address = fvk.address(Diversifier::from_bytes(rng.random()), Scope::External);
        (address, NoteValue::from_raw(value))
    });
    JoinSplitWitness::new(fvk, None, tree.anchor(), inputs, outputs, rng)
}

/// Compile the pinned reference JS2 Recovery key. If requested, prove the
/// synthetic case and verify the serialized proof.
pub fn trace_js<R: CryptoRng + SeedableRng<Seed = [u8; 32]>>(
    case: usize,
    prove: bool,
) -> Result<Vec<u8>, &'static str> {
    let key = RecoveryKey::<2>::from_circuit(&IronwoodJoinSplit::unknown())
        .map_err(|_| "JS2 pinned Recovery key generation failed")?;
    if !prove {
        return Ok(Vec::new());
    }
    let mut rng = seeded_rng::<R>(JS2_RECIPE, case)?;
    let sk = SpendingKey::random(&mut rng);
    let witness: JoinSplitWitness<2> = synthetic_witness(
        FullViewingKey::from(&sk),
        core::array::from_fn(|slot| SPENT[slot]),
        core::array::from_fn(|slot| CREATED[slot]),
        &mut rng,
    )
    .map_err(|_| "JS2 synthetic witness construction failed")?;
    let instance = witness.instance(rng.random());
    let (inputs, outputs) = witness.notes();
    let circuit = IronwoodJoinSplit::<2, true> {
        sk: Value::known(sk),
        inputs,
        outputs,
    };
    let bytes = key
        .prove(&circuit, &instance)
        .map_err(|_| "JS2 Recovery prover failed")?
        .to_bytes();
    let decoded = key
        .decode_proof(&instance.to_halo2_instance(), &bytes)
        .ok_or("JS2 Recovery proof decoding failed")?;
    if !key.verify(&instance, &decoded) {
        return Err("JS2 Recovery proof verification failed");
    }
    Ok(bytes)
}

/// Compile the wallet's pinned Payment key for two or five notes. If requested,
/// prove a synthetic payment and check it with the transaction verifier's key.
pub fn trace_payment<R: CryptoRng + SeedableRng<Seed = [u8; 32]>, const N: usize>(
    case: usize,
    prove: bool,
    authorization: TracePaymentAuthorization,
) -> Result<Vec<u8>, String> {
    let key = BonsaiJoinSplitKey::<N>::new()?;
    if !prove {
        return Ok(Vec::new());
    }
    let mut rng = seeded_rng::<R>(PAYMENT_RECIPE, case)?;
    let sk = SpendingKey::random(&mut rng);
    let fvk = FullViewingKey::from(&sk);
    let sighash = rng.random();
    let spent = core::array::from_fn(|slot| SPENT[slot]);
    let created = core::array::from_fn(|slot| CREATED[slot]);
    let (witness, proof) = match authorization {
        TracePaymentAuthorization::SpendingKey => {
            let witness = synthetic_witness(fvk, spent, created, &mut rng)?;
            let proof = key.prove_with_spending_key(&sk, &witness, sighash, FIRST_INPUT)?;
            (witness, proof)
        }
        TracePaymentAuthorization::Bonsai => {
            let mut secrets = DeviceSecrets::derive(&sk);
            let signing_key = SigningKey::from_seed(
                KeyMode::Regular,
                &mut secrets.bonsai_secret,
                secrets.bonsai_public_seed,
            );
            let inputs = FIRST_INPUT..FIRST_INPUT + N as u16;
            let public_key = signing_key.public_key();
            let signature = signing_key
                .sign(&payment_message(&sighash, &inputs), CONTEXT)
                .map_err(|_| "synthetic Bonsai signing failed")?;
            let authorization = BonsaiAuthorization {
                public_key,
                signature,
                inputs,
            };
            let fvk = bonsai_viewing_key(&fvk, &public_key)
                .ok_or("invalid synthetic Bonsai viewing key")?;
            let witness = synthetic_witness(fvk, spent, created, &mut rng)?;
            let proof = key.prove(&authorization, &witness, sighash, FIRST_INPUT)?;
            (witness, proof)
        }
    };
    if !key
        .into_verifier()
        .verify(&witness.instance(sighash), FIRST_INPUT, &proof)
    {
        return Err("Payment transaction verifier rejected the proof".into());
    }
    Ok(proof.as_ref().to_vec())
}
