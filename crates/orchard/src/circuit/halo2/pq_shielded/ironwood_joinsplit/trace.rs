//! Reproducible synthetic input to the pinned 2×2 Recovery prover.

use alloc::vec::Vec;

use rand::{CryptoRng, RngExt, SeedableRng};

use super::{
    FullViewingKey, Instance, IronwoodJoinSplit, JoinSplitWitness, LegacyLeaf, Note, NoteValue,
    Nullifier, RecoveryTree, Rho, Scope, SpendingKey, Value, proof::RecoveryKey,
};
use crate::{NoteVersion, keys::Diversifier};

/// Domain for version one of the JS2 fixture's note and address randomness.
const RECIPE: &[u8] = b"hinoki-trace/js2/synthetic/v1";
/// Face values of the two populated inputs in transaction order.
const SPENT: [u64; 2] = [47, 31];
/// Face values of the two populated outputs in transaction order.
const CREATED: [u64; 2] = [53, 19];

fn synthetic<R: CryptoRng + SeedableRng<Seed = [u8; 32]>>(
    case: usize,
) -> Result<(IronwoodJoinSplit<2, true>, Instance<2>), &'static str> {
    let case = u64::try_from(case).map_err(|_| "JS2 case index exceeds u64")?;
    let seed = blake2s_simd::State::new()
        .update(RECIPE)
        .update(&case.to_le_bytes())
        .finalize();
    let mut rng = R::from_seed(*seed.as_array());
    let sk = SpendingKey::random(&mut rng);
    let fvk = FullViewingKey::from(&sk);
    let scopes = [Scope::External, Scope::Internal];
    let notes: [Note; 2] = core::array::from_fn(|slot| {
        let recipient = fvk.address(Diversifier::from_bytes(rng.random()), scopes[slot]);
        let rho = Rho::from_nf_old(Nullifier::dummy(&mut rng));
        Note::new(
            recipient,
            NoteValue::from_raw(SPENT[slot]),
            rho,
            NoteVersion::V3,
            &mut rng,
        )
    });
    let leaves = notes.each_ref().map(LegacyLeaf::from);
    let tree = RecoveryTree::build(leaves).ok_or("JS2 synthetic tree construction failed")?;
    let input = |slot: usize| {
        tree.path(slot as u32, leaves[slot])
            .map(|path| (notes[slot], path))
            .ok_or("JS2 synthetic leaf is missing")
    };
    let inputs = [input(0)?, input(1)?];
    let outputs = CREATED.map(|value| {
        let address = fvk.address(Diversifier::from_bytes(rng.random()), Scope::External);
        (address, NoteValue::from_raw(value))
    });
    let witness = JoinSplitWitness::new(fvk, None, tree.anchor(), inputs, outputs, &mut rng)
        .map_err(|_| "JS2 synthetic witness construction failed")?;
    let instance = witness.instance(rng.random());
    let (inputs, outputs) = witness.notes();
    Ok((
        IronwoodJoinSplit {
            sk: Value::known(sk),
            inputs,
            outputs,
        },
        instance,
    ))
}

/// Compile the pinned JS2 Recovery key. If requested, prove a synthetic case and
/// verify the serialized proof with the production decoder and verifier.
/// The recorder selects ChaCha12 explicitly so the fixture stream stays
/// reproducible across changes to the default RNG.
pub fn trace_js<R: CryptoRng + SeedableRng<Seed = [u8; 32]>>(
    case: usize,
    prove: bool,
) -> Result<Vec<u8>, &'static str> {
    let key = RecoveryKey::<2>::from_circuit(&IronwoodJoinSplit::unknown())
        .map_err(|_| "JS2 pinned Recovery key generation failed")?;
    if !prove {
        return Ok(Vec::new());
    }
    let (circuit, instance) = synthetic::<R>(case)?;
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
