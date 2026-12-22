//! Binary gates of the hardware-wallet form, added after the recovery statement's
//! own membership paths and delegated hashes.
//!
//! Both modes open the key commitment
//! `C = BLAKE2b-512("Zcash_ExpandSeed", r || 0xFE || ak || nk || rivk_ext || k)`
//! from the key words that the field circuit binds. The validity mode binds `C`
//! to its public words. The payment mode derives `k` from a Bonsai public key,
//! shows that `H_reg(C)` is a leaf of the key switch tree at its public root, and
//! checks a Bonsai signature over the public `SigHash`.

use alloc::vec::Vec;
use core::array;

use crate::backend::halo2_gadgets::{
    blake2b::binary::hash as blake2b, utilities::blake3::binary::derive_key_block,
};
use crate::backend::halo2_proofs::plonk::hinoki::{BinaryCircuitBuilder, BinaryWire, CellAddress};

use crate::note::PRF_EXPAND_PERSONALIZATION;

use super::{
    super::tree::DEPTH,
    BONSAI_KEY_ID_PERSONALIZATION, COMMITMENT_DOMAIN, KEY_WORDS,
    bonsai::{self, PUBLIC_KEY_BYTES, SIGNATURE_BYTES},
    tree::{REGISTRATION_CONTEXT, key_switch_node_context},
};

/// Bits in a 64-bit field word that the field circuit binds.
const WORD_BITS: usize = u64::BITS as usize;
/// Bits in a BLAKE3 word.
const BLAKE3_WORD_BITS: usize = u32::BITS as usize;
/// Bits in a 256-bit value: `r`, `k`, a tree digest, `SigHash`.
const DIGEST_BITS: usize = 256;
/// Bits in each half of a root or `SigHash`, as the public columns hold them.
const LIMB_BITS: usize = 128;
/// Three-operand word additions for `C`, `H_reg(C)` and its path. The same budget
/// as Adam's Keystone spend probe, which measured these gates.
const WORD_ADDITIONS: usize = 4_000;

/// Allocate `count` fresh input wires and add them to `allocated`.
fn inputs(
    circuit: &mut BinaryCircuitBuilder,
    count: usize,
    allocated: &mut usize,
) -> Result<Vec<BinaryWire>, &'static str> {
    *allocated += count;
    (0..count).map(|_| circuit.input()).collect()
}

/// Add the gates of `bindings`' mode and return how many inputs they allocated.
/// [`witness`] encodes the inputs in the same order.
pub(super) fn add(
    circuit: &mut BinaryCircuitBuilder,
    bindings: &Bindings,
) -> Result<usize, &'static str> {
    *circuit = core::mem::take(circuit).with_word_additions(0, WORD_ADDITIONS);
    let mut allocated = 0;

    // `ak`, `nk` and `rivk_ext`, bit for bit the words the field circuit uses.
    let keys = inputs(circuit, KEY_WORDS * WORD_BITS, &mut allocated)?;
    for (&cell, bits) in bindings.keys.iter().zip(keys.chunks_exact(WORD_BITS)) {
        circuit.bind(cell, bits)?;
    }
    let trapdoor = inputs(circuit, DIGEST_BITS, &mut allocated)?;
    let (extra, payment) = match bindings.mode {
        Mode::Validity { .. } => (inputs(circuit, DIGEST_BITS, &mut allocated)?, None),
        Mode::Payment { .. } => {
            let public_key = inputs(circuit, 8 * PUBLIC_KEY_BYTES, &mut allocated)?;
            let digest = blake2b(circuit, BONSAI_KEY_ID_PERSONALIZATION, &public_key)?;
            let extra = digest[..DIGEST_BITS / WORD_BITS]
                .iter()
                .flatten()
                .cloned()
                .collect();
            (extra, Some(public_key))
        }
    };
    let domain = (0..u8::BITS).map(|bit| BinaryWire::constant(COMMITMENT_DOMAIN >> bit & 1 != 0));
    let message: Vec<_> = trapdoor
        .into_iter()
        .chain(domain)
        .chain(keys)
        .chain(extra)
        .collect();
    let commitment = blake2b(circuit, PRF_EXPAND_PERSONALIZATION, &message)?;

    let (key_switches, sighash, accepted) = match &bindings.mode {
        Mode::Validity { commitment: cells } => {
            for (&cell, word) in cells.iter().zip(&commitment) {
                circuit.bind(cell, word)?;
            }
            return Ok(allocated);
        }
        Mode::Payment {
            key_switches,
            sighash,
            accepted,
        } => (key_switches, sighash, *accepted),
    };

    // `H_reg(C)` and its path to the public root of the key switch tree.
    let bits: Vec<_> = commitment.iter().flatten().cloned().collect();
    let leaf =
        array::from_fn(|word| array::from_fn(|bit| bits[word * BLAKE3_WORD_BITS + bit].clone()));
    let mut node = derive_key_block(circuit, REGISTRATION_CONTEXT, &leaf)?;
    for level in 0..DEPTH {
        let direction = inputs(circuit, 1, &mut allocated)?.remove(0);
        let sibling = inputs(circuit, DIGEST_BITS, &mut allocated)?;
        let mut block: [[BinaryWire; BLAKE3_WORD_BITS]; 16] =
            array::from_fn(|_| array::from_fn(|_| BinaryWire::default()));
        for (word, mine) in node.iter().enumerate() {
            for (bit, mine) in mine.iter().enumerate() {
                let theirs = &sibling[word * BLAKE3_WORD_BITS + bit];
                // Swap the pair when the node is a right child.
                let swap = circuit.and(&circuit.xor(mine, theirs)?, &direction)?;
                block[word][bit] = circuit.xor(mine, &swap)?;
                block[word + node.len()][bit] = circuit.xor(theirs, &swap)?;
            }
        }
        node = derive_key_block(circuit, &key_switch_node_context(level), &block)?;
    }
    let root: Vec<_> = node.into_iter().flatten().collect();
    for (&cell, bits) in key_switches.iter().zip(root.chunks_exact(LIMB_BITS)) {
        circuit.bind(cell, bits)?;
    }

    // A Bonsai signature over `SigHash`.
    let message = inputs(circuit, DIGEST_BITS, &mut allocated)?;
    for (&cell, bits) in sighash.iter().zip(message.chunks_exact(LIMB_BITS)) {
        circuit.bind(cell, bits)?;
    }
    let signature = inputs(circuit, 8 * SIGNATURE_BYTES, &mut allocated)?;
    let public_key = payment.expect("payment mode has a public key");
    let rejected = bonsai::verify_signature(circuit, &message, &public_key, &signature);
    circuit.bind(accepted, &[rejected])?;
    Ok(allocated)
}

/// The field cells that the gates bind, as [`super::bind_cells`] assigns them.
pub(super) struct Bindings {
    /// The words of `ak`, `nk` and `rivk_ext`.
    pub(super) keys: Vec<CellAddress>,
    pub(super) mode: Mode,
}

/// The cells that each mode binds after the key words.
pub(super) enum Mode {
    /// The words of `C` from the public column.
    Validity { commitment: Vec<CellAddress> },
    /// The limbs of the key switch tree's root and of `SigHash` from the public
    /// columns, and a constant zero that the signature check's failure bit must
    /// equal.
    Payment {
        key_switches: Vec<CellAddress>,
        sighash: Vec<CellAddress>,
        accepted: CellAddress,
    },
}

/// The private inputs of the gates, in the order that [`add`] allocates them.
pub(super) struct Witness<'a> {
    /// `ak || nk || rivk_ext`.
    pub(super) keys: &'a [u8; 96],
    pub(super) trapdoor: &'a [u8; 32],
    pub(super) mode: WitnessMode<'a>,
}

/// The private inputs that depend on the mode.
pub(super) enum WitnessMode<'a> {
    Validity {
        extra: &'a [u8; 32],
    },
    Payment {
        public_key: &'a [u8],
        registration: &'a super::TreePath,
        sighash: &'a [u8; 32],
        signature: &'a [u8],
    },
}

/// Encode `witness` as the inputs of [`add`].
pub(super) fn witness(witness: &Witness<'_>) -> Result<Vec<bool>, &'static str> {
    let bits = |bytes: &[u8]| -> Vec<bool> {
        bytes
            .iter()
            .flat_map(|byte| (0..u8::BITS).map(move |bit| byte >> bit & 1 != 0))
            .collect()
    };
    let mut inputs = bits(witness.keys);
    inputs.extend(bits(witness.trapdoor));
    match &witness.mode {
        WitnessMode::Validity { extra } => inputs.extend(bits(*extra)),
        WitnessMode::Payment {
            public_key,
            registration,
            sighash,
            signature,
        } => {
            if public_key.len() != PUBLIC_KEY_BYTES || signature.len() != SIGNATURE_BYTES {
                return Err("Bonsai key or signature has the wrong length");
            }
            inputs.extend(bits(public_key));
            for (level, sibling) in registration.siblings.iter().enumerate() {
                inputs.push(registration.position >> level & 1 != 0);
                inputs.extend(bits(sibling));
            }
            inputs.extend(bits(*sighash));
            inputs.extend(bits(signature));
        }
    }
    Ok(inputs)
}
