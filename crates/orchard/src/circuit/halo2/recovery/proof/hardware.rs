//! Binary gates of a hardware wallet's authorization.
//!
//! From the keys that the field circuit binds and a Bonsai public key `pk`, they compute
//! `C = PRF^expand_r([D] || ak || nk || rivk_ext || pk)`, hash `C` up its path in the key
//! switch tree, and check a signature of `pk` over `SigHash`. They require nothing
//! themselves. The field circuit gets the root and whether the signature fails, and
//! decides whether they count.

use alloc::vec::Vec;
use core::array;

use crate::backend::halo2_gadgets::{
    blake2b::binary::{hash as blake2b, message_bits},
    utilities::blake3::binary::derive_key_block,
};
use crate::backend::halo2_proofs::plonk::hinoki::{BinaryCircuitBuilder, BinaryWire, CellAddress};

use super::{
    super::{
        FIELD_BYTES, SIGHASH_BYTES, SIGHASH_WORD_BYTES, SIGHASH_WORDS, WORD_BITS,
        authorization::{self, HardwareAuthorization, KEY_WORDS},
        key_switch_tree::{LEAF_CONTEXT, node_context},
        tree::{DEPTH, ROOT_LIMB_BYTES},
    },
    binary::{Word, children},
    bonsai,
};
use crate::{
    hardware_wallet::{COMMITMENT_DOMAIN, KEY_BYTES, PUBLIC_KEY_BYTES, SIGNATURE_BYTES},
    note::PRF_EXPAND_PERSONALIZATION,
};

const BYTE_BITS: usize = u8::BITS as usize;
/// Budget for three-operand word additions in the hashes of `C` and its path.
const HASH_WORD_BUDGET: usize = 4_000;

/// Allocate the wires of `count` input bytes.
fn input_bytes(
    circuit: &mut BinaryCircuitBuilder,
    count: usize,
) -> Result<Vec<BinaryWire>, &'static str> {
    (0..count * BYTE_BITS).map(|_| circuit.input()).collect()
}

/// Add the gates, bound to the cells of [`authorization::REGION`] in their order.
/// [`witness`] encodes the inputs in the order that this allocates them.
pub(super) fn add(
    circuit: &mut BinaryCircuitBuilder,
    cells: &[CellAddress; authorization::CELLS],
) -> Result<(), &'static str> {
    let mut cells = cells.iter().copied();
    let mut bind = |circuit: &mut BinaryCircuitBuilder, wires: &[BinaryWire], bits: usize| {
        wires
            .chunks_exact(bits)
            .zip(cells.by_ref())
            .try_for_each(|(wires, cell)| circuit.bind(cell, wires))
    };
    let keys = input_bytes(circuit, KEY_WORDS * WORD_BITS / BYTE_BITS)?;
    bind(circuit, &keys, WORD_BITS)?;
    let sighash = input_bytes(circuit, SIGHASH_BYTES)?;
    bind(circuit, &sighash, SIGHASH_WORD_BYTES * BYTE_BITS)?;
    debug_assert_eq!(SIGHASH_WORDS * SIGHASH_WORD_BYTES, SIGHASH_BYTES);

    // `C`, from the same wires of `pk` that the signature check takes.
    *circuit = core::mem::take(circuit).with_word_additions(0, HASH_WORD_BUDGET);
    let trapdoor = input_bytes(circuit, KEY_BYTES)?;
    let public_key = input_bytes(circuit, PUBLIC_KEY_BYTES)?;
    let domain = message_bits(&[COMMITMENT_DOMAIN]).map(BinaryWire::constant);
    let preimage: Vec<_> = trapdoor
        .into_iter()
        .chain(domain)
        .chain(keys)
        .chain(public_key.iter().cloned())
        .collect();
    let commitment = blake2b(circuit, PRF_EXPAND_PERSONALIZATION, &preimage)?;

    // The path of `C` in the key switch tree.
    let mut bits = commitment.into_iter().flatten();
    let leaf = array::from_fn(|_| array::from_fn(|_| bits.next().expect("64 bytes")));
    let mut digest: [Word; 8] = derive_key_block(circuit, LEAF_CONTEXT, &leaf)?;
    for level in 0..DEPTH {
        let block = children(circuit, &digest)?;
        digest = derive_key_block(circuit, &node_context(level), &block)?;
    }
    let root: Vec<_> = digest.into_iter().flatten().collect();
    bind(circuit, &root, ROOT_LIMB_BYTES * BYTE_BITS)?;

    let signature = input_bytes(circuit, SIGNATURE_BYTES)?;
    let rejected = bonsai::verify_signature(circuit, &sighash, &public_key, &signature);
    bind(circuit, &[rejected], 1)?;
    match cells.next() {
        // A prover could give an unbound cell and its gates different values.
        Some(_) => Err("unbound cell of a hardware wallet's authorization"),
        None => Ok(()),
    }
}

/// Encode the inputs of [`add`] for `wallet`, with the keys that the field circuit
/// witnesses and the public `sighash`.
pub(super) fn witness(
    keys: &[[u8; FIELD_BYTES]; 3],
    sighash: &[u8; SIGHASH_BYTES],
    wallet: &HardwareAuthorization,
) -> Vec<bool> {
    let mut inputs: Vec<_> = message_bits(keys.as_flattened())
        .chain(message_bits(sighash))
        .chain(message_bits(&wallet.trapdoor.to_bytes()))
        .chain(message_bits(&wallet.public_key))
        .collect();
    for (level, sibling) in wallet.path.siblings.iter().enumerate() {
        inputs.push(wallet.path.position >> level & 1 != 0);
        inputs.extend(message_bits(sibling));
    }
    inputs.extend(message_bits(&wallet.signature));
    inputs
}

#[cfg(test)]
mod tests {
    use super::{
        super::{
            super::{
                Fp, IronwoodJoinSplit, KeyCommitment, SpendAuthorization,
                authorization::Authorization,
                key_bytes, row_log,
                testing::NOTES,
                tests::wallet::{SIGHASH, Wallet},
            },
            RecoveryKey, instance_refs, paths, witness_inputs,
        },
        *,
    };
    use crate::{
        backend::halo2_proofs::{circuit::Value, dev::MockProver},
        hardware_wallet::{KeyCommitmentExtra, commitment_preimage},
    };

    /// The field circuit accepts a software wallet's payment whatever the unused half
    /// computes, so only the binding of each key and `SigHash` word can reject a trace
    /// that takes another value for it.
    #[test]
    fn binds_every_key_and_sighash_word() {
        let mut wallet = Wallet::new();
        let (_, root) = wallet.hardware();
        let witness = wallet.witness::<NOTES>();
        let instance = witness.instance(SIGHASH);
        let columns = instance.payment_columns(&root);
        let instances = instance_refs(&columns);
        let (inputs, outputs) = witness.notes();
        let mut circuit = IronwoodJoinSplit::<NOTES, true> {
            keys: Value::known(key_bytes(&wallet.fvk)),
            authorization: Authorization::new(
                &wallet.fvk,
                SpendAuthorization::SpendingKey(&wallet.sk),
            ),
            inputs,
            outputs,
        };
        let key = RecoveryKey::from_circuit(&circuit).unwrap();
        let paths = paths(&circuit.inputs).unwrap();
        let honest = witness_inputs(&key.recipe, &circuit, &SIGHASH, &paths).unwrap();
        let unused = circuit.authorization.wallet.clone().unwrap();
        let first = honest.len() - super::witness(&key_bytes(&wallet.fvk), &SIGHASH, &unused).len();

        let extra = KeyCommitmentExtra::from_bytes(unused.public_key);
        let preimage = commitment_preimage(&wallet.fvk, &extra, &unused.trapdoor);
        let sighash_bits = SIGHASH_WORD_BYTES * BYTE_BITS;
        let key_bits = KEY_WORDS * WORD_BITS;
        let changes = (0..key_bits)
            .step_by(WORD_BITS)
            .chain((key_bits..key_bits + SIGHASH_WORDS * sighash_bits).step_by(sighash_bits));
        for change in core::iter::once(None).chain(changes.map(Some)) {
            let mut inputs = honest.clone();
            let mut preimage = preimage.clone();
            if let Some(bit) = change {
                inputs[first + bit] ^= true;
                if bit < key_bits {
                    preimage[KEY_BYTES + 1 + bit / BYTE_BITS] ^= 1;
                }
            }
            let computed = unused.path.root(&KeyCommitment::from_bytes(
                *blake2b_simd::Params::new()
                    .personal(PRF_EXPAND_PERSONALIZATION)
                    .hash(&preimage)
                    .as_array(),
            ));
            circuit.authorization.key_switch_root = Value::known(computed);
            MockProver::<Fp>::run(row_log(NOTES), &circuit, columns.clone())
                .unwrap()
                .assert_satisfied();
            let accepted = key
                .key
                .prove_circuit_with_binary(&circuit, &instances, &inputs)
                .is_ok_and(|proof| key.verify(&instance, &root, &proof));
            assert_eq!(accepted, change.is_none(), "input bit {change:?}");
        }
    }
}
