//! Exact byte witnesses for the BLAKE2b calls delegated by the recovery circuit.
//!
//! The order is the synthesis order, not a sort of witness labels: `ask`, `nk`,
//! external `rivk`, internal `rivk`, followed by `psi` and `rcm` for each input
//! and its corresponding output. Key construction discovers the cells without
//! witnesses; this module only supplies the bytes for those already-fixed calls.

use alloc::{vec, vec::Vec};

use crate::backend::{ff::PrimeField, halo2_proofs::circuit::Value};

use crate::hardware_wallet::{
    KEY_COMMITMENT_EXTRA_BYTES, KEY_SWITCH_INPUTS, KEY_SWITCH_OUTPUTS, ONE_TIME_RIVK_DOMAIN,
    ONE_TIME_SUFFIX_BYTES, OneTimeKeyId, QK_RIVK_DOMAIN,
};
use crate::keys::{
    CommitIvkRandomness, FullViewingKey, NullifierDerivingKey, SpendAuthorizingKey,
    SpendValidatingKey, SpendingKey,
};

use super::super::{
    FIELD_BYTES, InputNote, IronwoodJoinSplit, JoinSplitWitness, KEY_BYTES, OutputNote, key_bytes,
    note::{PREIMAGE_BYTES, qr_preimage, qr_preimage_from_parts},
    prf_expand::{
        ASK_DOMAIN, INTERNAL_RIVK_DOMAIN, KEY_PREIMAGE_BYTES, LEGACY_RIVK_DOMAIN, NK_DOMAIN,
        PSI_DOMAIN,
    },
};

/// `ask`, `nk`, external `rivk`, and internal `rivk` are shared by all notes.
const SHARED_KEY_CALLS: usize = 4;
/// The calls that derive `ask`, `nk` and external `rivk` from `sk`. They come first, and
/// the key switch validity statement, which witnesses those keys, omits them.
const SPENDING_KEY_CALLS: usize = SHARED_KEY_CALLS - 1;
/// Each input and output note derives `psi` and `rcm`.
const CALLS_PER_NOTE: usize = 2;
/// The internal-rivk PRF additionally absorbs canonical `ak` and `nk`.
const INTERNAL_PREIMAGE_BYTES: usize = KEY_PREIMAGE_BYTES + 2 * FIELD_BYTES;
/// The PRF of a one-time `rivk` absorbs what names the key after those.
const ONE_TIME_PREIMAGE_BYTES: usize = INTERNAL_PREIMAGE_BYTES + ONE_TIME_SUFFIX_BYTES;
/// `psi` absorbs the note's canonical `rho` after the key and domain byte.
const PSI_PREIMAGE_BYTES: usize = KEY_PREIMAGE_BYTES + FIELD_BYTES;

/// The key commitment absorbs `ak`, `nk`, `rivk_ext` and the `extra` bytes.
const COMMITMENT_PREIMAGE_BYTES: usize =
    KEY_PREIMAGE_BYTES + 3 * FIELD_BYTES + KEY_COMMITMENT_EXTRA_BYTES;

/// The number of calls in a JoinSplit of `inputs` and `outputs`. Every call is present
/// even when an input or output has zero value.
pub(super) const fn calls(inputs: usize, outputs: usize) -> usize {
    SHARED_KEY_CALLS + (inputs + outputs) * CALLS_PER_NOTE
}

/// The exact call lengths of a JoinSplit of `inputs` and `outputs`, in synthesis order,
/// independent of witness values.
pub(super) fn lengths(inputs: usize, outputs: usize) -> Vec<usize> {
    let mut lengths = vec![KEY_PREIMAGE_BYTES; calls(inputs, outputs)];
    lengths[SHARED_KEY_CALLS - 1] = INTERNAL_PREIMAGE_BYTES;
    for note in lengths[SHARED_KEY_CALLS..]
        .as_chunks_mut::<CALLS_PER_NOTE>()
        .0
    {
        note[0] = PSI_PREIMAGE_BYTES;
        note[1] = PREIMAGE_BYTES;
    }
    lengths
}

/// The call lengths of a key switch validity statement: the JoinSplit's without the
/// calls on `sk`, with the one of a one-time `rivk` after the internal one, then the
/// commitment's.
pub(crate) fn validity_lengths() -> Vec<usize> {
    let mut lengths = lengths(KEY_SWITCH_INPUTS, KEY_SWITCH_OUTPUTS).split_off(SPENDING_KEY_CALLS);
    lengths.insert(1, ONE_TIME_PREIMAGE_BYTES);
    lengths.push(COMMITMENT_PREIMAGE_BYTES);
    lengths
}

/// The payment call that derives external `rivk`, after `ask` and `nk`.
pub(super) const PAYMENT_EXTERNAL_RIVK_CALL: usize = SPENDING_KEY_CALLS - 1;

/// The payment's external `rivk` input accommodates the longer Bonsai
/// preimage. A one-time `rivk` follows the internal one.
pub(super) fn payment_lengths(notes: usize) -> Vec<usize> {
    let mut lengths = lengths(notes, notes);
    lengths.insert(SHARED_KEY_CALLS, ONE_TIME_PREIMAGE_BYTES);
    lengths[PAYMENT_EXTERNAL_RIVK_CALL] = INTERNAL_PREIMAGE_BYTES;
    lengths
}

/// Encode all native hash inputs in the same order as `IronwoodJoinSplit::synthesize`.
///
/// This deliberately does not inspect nondeterministic-advice labels, derive
/// bytes from reduced digest words, or run a second circuit synthesis. In
/// particular, output `rho` comes from the output witness, not from recomputing
/// the corresponding nullifier: the arithmetic relation must check their equality.
/// A missing witness is an error, never a reason to omit a call.
pub(super) fn capture<const N: usize, const BINARY_BLAKE2B: bool>(
    circuit: &IronwoodJoinSplit<N, BINARY_BLAKE2B>,
) -> Result<Vec<Vec<u8>>, &'static str> {
    let mut preimages = Vec::with_capacity(calls(N, N));
    preimages.extend(keys(known(circuit.sk.as_ref())?));
    push_note_calls(&mut preimages, &circuit.inputs, &circuit.outputs)?;

    debug_assert_eq!(
        preimages.iter().map(Vec::len).collect::<Vec<_>>(),
        lengths(N, N)
    );
    Ok(preimages)
}

/// Encode the hash inputs of a key switch validity statement, in the order of its
/// synthesis. `commitment` is the preimage of its key commitment.
pub(crate) fn capture_validity(
    witness: &JoinSplitWitness<KEY_SWITCH_INPUTS, KEY_SWITCH_OUTPUTS>,
    commitment: Vec<u8>,
) -> Result<Vec<Vec<u8>>, &'static str> {
    let (inputs, outputs) = witness.notes();
    let mut preimages = vec![
        internal_rivk(witness.viewing_key()),
        one_time_rivk(witness.viewing_key(), witness.one_time_key()),
    ];
    push_note_calls(&mut preimages, &inputs, &outputs)?;
    preimages.push(commitment);
    Ok(preimages)
}

/// Encode the hash inputs of a payment in synthesis order. The shared
/// external `rivk` call always receives the `ak` and `nk` bytes. Its
/// domain separator controls whether it absorbs them.
pub(super) fn capture_payment<const N: usize>(
    witness: &JoinSplitWitness<N>,
    by_sk: bool,
    sk: &[u8; KEY_BYTES],
    qk: &[u8; KEY_BYTES],
) -> Result<Vec<Vec<u8>>, &'static str> {
    let (inputs, outputs) = witness.notes();
    let [ak, nk, _] = key_bytes(witness.viewing_key());
    let (key, domain) = if by_sk {
        (sk, LEGACY_RIVK_DOMAIN)
    } else {
        (qk, QK_RIVK_DOMAIN)
    };
    let mut preimages = vec![
        prf(sk, ASK_DOMAIN, &[]),
        prf(sk, NK_DOMAIN, &[]),
        prf(key, domain, &[&ak, &nk]),
        internal_rivk(witness.viewing_key()),
        one_time_rivk(witness.viewing_key(), witness.one_time_key()),
    ];
    push_note_calls(&mut preimages, &inputs, &outputs)?;
    Ok(preimages)
}

/// Encode the `psi` and `rcm` calls of each input and its corresponding output, if it
/// has one.
fn push_note_calls(
    preimages: &mut Vec<Vec<u8>>,
    inputs: &[InputNote],
    outputs: &[OutputNote],
) -> Result<(), &'static str> {
    for (index, input) in inputs.iter().enumerate() {
        let input = known(input.note.as_ref())?;
        preimages.push(prf(
            input.rseed().as_bytes(),
            PSI_DOMAIN,
            &[&input.rho().to_bytes()],
        ));
        preimages.push(qr_preimage(input).to_vec());
        if let Some(output) = outputs.get(index) {
            preimages.extend(output_note(output)?);
        }
    }
    Ok(())
}

/// The preimages of `ask`, `nk`, and the external and internal `rivk`.
pub(crate) fn keys(sk: &SpendingKey) -> [Vec<u8>; SHARED_KEY_CALLS] {
    // `SpendAuthorizingKey` normalizes the sign of its validating point, but
    // not its x-coordinate. These are the same canonical bytes that
    // `rivk_digest` absorbs from the reduced external rivk, ak and nk.
    let external_rivk = CommitIvkRandomness::from(sk).inner().to_repr();
    let ak = SpendValidatingKey::from(&SpendAuthorizingKey::from(sk)).to_bytes();
    let nk = NullifierDerivingKey::from(sk).to_bytes();
    [
        prf(sk.to_bytes(), ASK_DOMAIN, &[]),
        prf(sk.to_bytes(), NK_DOMAIN, &[]),
        prf(sk.to_bytes(), LEGACY_RIVK_DOMAIN, &[]),
        prf(&external_rivk, INTERNAL_RIVK_DOMAIN, &[&ak, &nk]),
    ]
}

/// The preimage of the internal `rivk` of `fvk`.
pub(crate) fn internal_rivk(fvk: &FullViewingKey) -> Vec<u8> {
    let [ak, nk, rivk] = key_bytes(fvk);
    prf(&rivk, INTERNAL_RIVK_DOMAIN, &[&ak, &nk])
}

/// The preimage of a one-time `rivk` of `fvk`. The circuit hashes a zero suffix if there
/// is no one-time key.
fn one_time_rivk(fvk: &FullViewingKey, one_time: Option<OneTimeKeyId>) -> Vec<u8> {
    let [ak, nk, rivk] = key_bytes(fvk);
    let suffix = one_time.map_or([0; _], |id| id.0);
    prf(&rivk, ONE_TIME_RIVK_DOMAIN, &[&ak, &nk, &suffix])
}

/// The preimages of the `psi` and `rcm` of an output note.
fn output_note(output: &OutputNote) -> Result<[Vec<u8>; CALLS_PER_NOTE], &'static str> {
    let rseed = known(output.rseed.as_ref())?;
    let rho = known(output.rho)?;
    let (g_d, pk_d) = (known(output.g_d)?, known(output.pk_d)?);
    Ok([
        prf(rseed.as_bytes(), PSI_DOMAIN, &[&rho.to_bytes()]),
        qr_preimage_from_parts(rseed, g_d, pk_d, known(output.value)?, rho).to_vec(),
    ])
}

/// Read a proving witness without making a missing value affect the call schedule.
pub(crate) fn known<T>(value: Value<T>) -> Result<T, &'static str> {
    let mut known = None;
    value.map(|value| known = Some(value));
    known.ok_or("missing Orchard BLAKE2b preimage witness")
}

fn prf(key: &[u8; KEY_BYTES], domain: u8, inputs: &[&[u8]]) -> Vec<u8> {
    let mut preimage = key.to_vec();
    preimage.push(domain);
    for input in inputs {
        preimage.extend_from_slice(input);
    }
    preimage
}

#[cfg(test)]
mod tests {
    use crate::backend::group::Curve;
    use crate::backend::halo2_proofs::plonk::Circuit;
    use proptest::prelude::*;
    use zcash_spec::PrfExpand;

    use crate::{
        Note, NoteVersion,
        keys::{Scope, testing::arb_spending_key},
        note::{PRF_EXPAND_PERSONALIZATION, testing::arb_note},
        spec::{to_base, to_scalar},
        value::{NoteValue, testing::arb_note_value},
    };

    use super::super::super::{
        InputNote,
        testing::{NOTES, join_split_fixture},
    };
    use super::*;

    /// Native-only encoding checks are cheap enough to exercise several witnesses.
    const CASES: u32 = 16;

    fn digest(preimage: &[u8]) -> [u8; blake2b_simd::OUTBYTES] {
        *blake2b_simd::Params::new()
            .personal(PRF_EXPAND_PERSONALIZATION)
            .hash(preimage)
            .as_array()
    }

    fn check_note(calls: &[Vec<u8>], note: &Note) {
        assert_eq!(calls.len(), CALLS_PER_NOTE);
        let psi = digest(&calls[0]);
        assert_eq!(
            psi,
            PrfExpand::PSI.with(note.rseed().as_bytes(), &note.rho().to_bytes())
        );
        assert_eq!(to_base(psi), note.psi());
        assert_eq!(to_scalar(digest(&calls[1])), note.rcm().inner());
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(CASES))]

        #[test]
        fn captures_every_native_digest_in_synthesis_order(
            sk in arb_spending_key(),
            inputs in prop::array::uniform2(arb_note_value().prop_flat_map(|value| arb_note(value, NoteVersion::V3))),
            outputs in prop::array::uniform2(arb_note_value().prop_flat_map(|value| arb_note(value, NoteVersion::V3))),
        ) {
            // Ownership, membership and balance are irrelevant to extracting the
            // actual witnessed hash inputs. The arithmetic circuit checks them.
            let circuit: IronwoodJoinSplit<NOTES, true> = IronwoodJoinSplit {
                sk: Value::known(sk),
                inputs: inputs.each_ref().map(|note| InputNote {
                    note: Value::known(*note),
                    g_d: Value::known(note.recipient().g_d().to_affine()),
                    path: None,
                    scope: Value::known(Scope::External),
                }),
                outputs: outputs.each_ref().map(|note| OutputNote {
                    g_d: Value::known(note.recipient().g_d().to_affine()),
                    pk_d: Value::known(note.recipient().pk_d().inner().to_affine()),
                    value: Value::known(note.value()),
                    rho: Value::known(note.rho()),
                    rseed: Value::known(*note.rseed()),
                }),
            };
            let calls = capture(&circuit).unwrap();
            prop_assert_eq!(calls.iter().map(Vec::len).collect::<Vec<_>>(), lengths(NOTES, NOTES));
            let sk = known(circuit.sk.as_ref()).unwrap();
            prop_assert_eq!(digest(&calls[0]), PrfExpand::ORCHARD_ASK.with(sk.to_bytes()));
            prop_assert_eq!(digest(&calls[1]), PrfExpand::ORCHARD_NK.with(sk.to_bytes()));
            prop_assert_eq!(digest(&calls[2]), PrfExpand::ORCHARD_RIVK.with(sk.to_bytes()));
            let external_rivk = CommitIvkRandomness::from(sk).inner().to_repr();
            let ak = SpendValidatingKey::from(&SpendAuthorizingKey::from(sk)).to_bytes();
            let nk = NullifierDerivingKey::from(sk).to_bytes();
            prop_assert_eq!(
                digest(&calls[SHARED_KEY_CALLS - 1]),
                PrfExpand::ORCHARD_RIVK_INTERNAL.with(&external_rivk, &ak, &nk)
            );
            let (note_calls, _) = calls[SHARED_KEY_CALLS..].as_chunks::<CALLS_PER_NOTE>();
            let mut calls = note_calls.iter();
            for (input, output) in inputs.iter().zip(&outputs) {
                check_note(calls.next().unwrap(), input);
                check_note(calls.next().unwrap(), output);
            }
            prop_assert!(calls.next().is_none());

            // Zero-value notes still have precisely the same scheduled calls.
            let mut circuit = circuit;
            for output in &mut circuit.outputs {
                output.value = Value::known(NoteValue::ZERO);
            }
            prop_assert_eq!(capture(&circuit).unwrap().iter().map(Vec::len).collect::<Vec<_>>(), lengths(NOTES, NOTES));
            prop_assert!(capture(&circuit.without_witnesses()).is_err());
        }
    }

    #[test]
    fn rejects_each_missing_hash_input() {
        let (mut circuit, _) = join_split_fixture();
        let sk = circuit.sk;
        circuit.sk = Value::unknown();
        assert!(capture(&circuit).is_err());
        circuit.sk = sk;
        for index in 0..NOTES {
            let note = circuit.inputs[index].note;
            circuit.inputs[index].note = Value::unknown();
            assert!(capture(&circuit).is_err());
            circuit.inputs[index].note = note;

            let output = &mut circuit.outputs[index];
            let (g_d, pk_d, value, rho, rseed) = (
                output.g_d,
                output.pk_d,
                output.value,
                output.rho,
                output.rseed,
            );
            circuit.outputs[index].g_d = Value::unknown();
            assert!(capture(&circuit).is_err());
            circuit.outputs[index].g_d = g_d;
            circuit.outputs[index].pk_d = Value::unknown();
            assert!(capture(&circuit).is_err());
            circuit.outputs[index].pk_d = pk_d;
            circuit.outputs[index].value = Value::unknown();
            assert!(capture(&circuit).is_err());
            circuit.outputs[index].value = value;
            circuit.outputs[index].rho = Value::unknown();
            assert!(capture(&circuit).is_err());
            circuit.outputs[index].rho = rho;
            circuit.outputs[index].rseed = Value::unknown();
            assert!(capture(&circuit).is_err());
            circuit.outputs[index].rseed = rseed;
        }
        assert!(capture(&circuit).is_ok());
    }
}
