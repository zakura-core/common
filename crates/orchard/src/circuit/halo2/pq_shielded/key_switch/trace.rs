//! Synthetic inputs for the wallet's key switch proofs.

use alloc::{string::String, vec::Vec};

use rand::{CryptoRng, RngExt, SeedableRng};
use zcash_note_encryption::Domain;

use super::{
    super::ironwood_joinsplit::{
        JoinSplitWitness, SIGHASH_BYTES,
        trace::{seeded_rng, synthetic_witness},
    },
    authorization::KeySwitchAuthKey,
    hardware_wallet::{
        KEY_BYTES, KEY_COMMITMENT_EXTRA_BYTES, KEY_SWITCH_INPUTS, KEY_SWITCH_OUTPUTS,
        KeyCommitment, KeyCommitmentExtra, KeyCommitmentTrapdoor, TrapdoorSecret,
    },
    orchard::{KeySwitchOrchardKey, KeySwitchOrchardWitness, OrchardRecoveryTree},
    statement::KEY_SWITCH_AUTH_MESSAGE_BYTES,
    validity::KeySwitchValidityKey,
};
use crate::{
    Note, NoteVersion,
    keys::{Diversifier, FullViewingKey, Scope, SpendingKey},
    note::{Nullifier, Rho},
    note_encryption::{CompactAction, OrchardDomain, OrchardNoteEncryption},
    value::NoteValue,
};

/// Identifies the versioned synthetic fixture recipe in input derivations.
const RECIPE: &[u8] = b"hinoki-trace/ks-auth/v1";

/// Runs pinned key generation and, when requested, proves and verifies a synthetic case.
///
/// Key generation alone returns an empty vector. A successful proof run returns the
/// encoded proof, after verification against the synthetic commitment and message.
pub fn trace_ks(case: usize, prove: bool) -> Result<Vec<u8>, &'static str> {
    let key =
        KeySwitchAuthKey::new().map_err(|_| "key switch authorization key generation failed")?;
    if !prove {
        return Ok(Vec::new());
    }

    let case = u64::try_from(case)
        .map_err(|_| "key switch authorization case does not fit in u64")?
        .to_le_bytes();
    let sk = Option::from(SpendingKey::from_bytes(derive::<KEY_BYTES>(b"sk", &case)))
        .ok_or("invalid synthetic key switch spending key")?;
    let extra =
        KeyCommitmentExtra::from_bytes(derive::<KEY_COMMITMENT_EXTRA_BYTES>(b"extra", &case));
    let trapdoor = TrapdoorSecret::from_spending_key(&sk).trapdoor(&extra);
    let commitment = KeyCommitment::derive(&FullViewingKey::from(&sk), &extra, &trapdoor);
    let mut message = [0; KEY_SWITCH_AUTH_MESSAGE_BYTES];
    message[..RECIPE.len()].copy_from_slice(RECIPE);
    message[KEY_SWITCH_AUTH_MESSAGE_BYTES - case.len()..].copy_from_slice(&case);

    let proof = key
        .prove(&sk, &extra, &trapdoor, &message)
        .map_err(|_| "key switch authorization proving failed")?;
    if !key.verify(&commitment, &message, &proof) {
        return Err("production key switch authorization verifier rejected the proof");
    }
    Ok(proof.as_bytes().to_vec())
}

fn derive<const N: usize>(purpose: &[u8], case: &[u8]) -> [u8; N] {
    let mut hash = blake2b_simd::Params::new().hash_length(N).to_state();
    hash.update(RECIPE).update(purpose).update(case);
    hash.finalize()
        .as_bytes()
        .try_into()
        .expect("digest has the requested output length")
}

/// Domain for the synthetic Ironwood and old-Orchard witnesses of one key switch.
const SWITCH_RECIPE: &[u8] = b"hinoki-trace/ks-join-split/synthetic/v1";
/// Every Ironwood input is populated with this value.
const IRONWOOD_INPUT_VALUE: u64 = 10;
/// The two Ironwood outputs leave a positive value balance.
const IRONWOOD_OUTPUT_VALUES: [u64; KEY_SWITCH_OUTPUTS] = [53, 39];
/// Spend an old Orchard note under each scope. The wallet pads the other slots.
const ORCHARD_INPUTS: [(Scope, u64); 2] = [(Scope::External, 9), (Scope::Internal, 5)];
/// The synthetic old Orchard notes have no memo.
const EMPTY_MEMO: [u8; 512] = [0; 512];

struct SyntheticSwitch {
    witness: JoinSplitWitness<KEY_SWITCH_INPUTS, KEY_SWITCH_OUTPUTS>,
    sighash: [u8; SIGHASH_BYTES],
    extra: KeyCommitmentExtra,
    trapdoor: KeyCommitmentTrapdoor,
}

impl SyntheticSwitch {
    fn new<R: CryptoRng + SeedableRng<Seed = [u8; 32]>>(case: usize) -> Result<(Self, R), String> {
        let mut rng = seeded_rng::<R>(SWITCH_RECIPE, case)?;
        let sk = SpendingKey::random(&mut rng);
        let witness = synthetic_witness(
            FullViewingKey::from(&sk),
            [IRONWOOD_INPUT_VALUE; KEY_SWITCH_INPUTS],
            IRONWOOD_OUTPUT_VALUES,
            &mut rng,
        )?;
        let sighash = rng.random();
        let extra = KeyCommitmentExtra::for_key_switch(&witness.nullifiers()[0]);
        let trapdoor = TrapdoorSecret::from_spending_key(&sk).trapdoor(&extra);
        Ok((
            Self {
                witness,
                sighash,
                extra,
                trapdoor,
            },
            rng,
        ))
    }

    fn commitment(&self) -> KeyCommitment {
        KeyCommitment::derive(self.witness.viewing_key(), &self.extra, &self.trapdoor)
    }
}

/// Compile the pinned 10×2 key switch validity key. If requested, prove and
/// verify the validity component as it is checked in a key switch.
pub fn trace_ks_validity<R: CryptoRng + SeedableRng<Seed = [u8; 32]>>(
    case: usize,
    prove: bool,
) -> Result<Vec<u8>, String> {
    let key = KeySwitchValidityKey::new()?;
    if !prove {
        return Ok(Vec::new());
    }
    let (case, _) = SyntheticSwitch::new::<R>(case)?;
    let proof = key.prove(&case.witness, &case.extra, &case.trapdoor, case.sighash)?;
    if !key.verify_validity(
        &case.witness.instance(case.sighash),
        &case.commitment(),
        &proof,
    ) {
        return Err("key switch validity verifier rejected the proof".into());
    }
    Ok(proof.as_ref().to_vec())
}

/// Compile the pinned key switch Orchard key. If requested, prove and verify
/// the old-Orchard spend component as it is checked in a key switch.
pub fn trace_ks_orchard<R: CryptoRng + SeedableRng<Seed = [u8; 32]>>(
    case: usize,
    prove: bool,
) -> Result<Vec<u8>, String> {
    let key = KeySwitchOrchardKey::new()?;
    if !prove {
        return Ok(Vec::new());
    }
    let (case, mut rng) = SyntheticSwitch::new::<R>(case)?;
    let fvk = case.witness.viewing_key();
    let actions = ORCHARD_INPUTS.map(|(scope, value)| {
        let recipient = fvk.address(Diversifier::from_bytes(rng.random()), scope);
        let nf = Nullifier::dummy(&mut rng);
        let note = Note::new(
            recipient,
            NoteValue::from_raw(value),
            Rho::from_nf_old(nf),
            NoteVersion::V2,
            &mut rng,
        );
        let encryption = OrchardNoteEncryption::new(None, note, EMPTY_MEMO);
        let ciphertext = encryption.encrypt_note_plaintext();
        CompactAction::from_parts(
            nf,
            note.commitment().into(),
            OrchardDomain::epk_bytes(encryption.epk()),
            *ciphertext.first_chunk().expect("the note comes first"),
        )
    });
    let tree =
        OrchardRecoveryTree::build(&actions).ok_or("synthetic Orchard tree construction failed")?;
    let paths: Vec<_> = (0..actions.len())
        .map(|slot| {
            tree.path(slot as u32)
                .expect("the tree contains each inserted note")
        })
        .collect();
    let witness = KeySwitchOrchardWitness::new(fvk.clone(), tree.anchor(), &paths, rng)?;
    let proof = key.prove(&witness, &case.extra, &case.trapdoor, case.sighash)?;
    if !key.decode_and_verify(
        &witness.instance(case.sighash).columns(&case.commitment()),
        proof.as_ref(),
    ) {
        return Err("key switch Orchard verifier rejected the proof".into());
    }
    Ok(proof.as_ref().to_vec())
}
