//! The hashes of the Orchard inputs, over binary wires.

use alloc::vec::Vec;
use core::array;

use crate::backend::ff::PrimeField;
use crate::backend::group::Curve;
#[cfg(feature = "multicore")]
use crate::backend::halo2_gadgets::utilities::hinoki::blake2b::binary::compression_bodies;
use crate::backend::halo2_gadgets::utilities::hinoki::{
    blake2b::binary::{CapturedHash, hash, hash_unassigned, message_bits},
    chacha20::keystream,
    hash_to_field::hash_to_field,
};
use crate::backend::pasta_curves::{
    arithmetic::CurveAffine,
    pallas::{self, Base as Fp},
};
use crate::constants::{KEY_DIVERSIFICATION_PERSONALIZATION, L_VALUE};
use crate::hardware_wallet::KEY_BYTES;
use crate::keys::{FullViewingKey, KDF_ORCHARD_PERSONALIZATION};
use crate::note::{ExtractedNoteCommitment, NoteVersion, PRF_EXPAND_PERSONALIZATION};
use hinoki::{BinaryCircuit, BinaryCircuitBuilder, BinaryWire, CellAddress};
#[cfg(feature = "multicore")]
use hinoki::{PrebuiltBlock, PrebuiltBlocks};

#[cfg(feature = "multicore")]
use super::super::ahead;

use super::super::{
    gadget::{
        prf_expand::{PSI_DOMAIN, RCM_DOMAIN},
        static_tree::{CIPHERTEXT_BYTES, DEPTH, Pool, root},
        wires::{BYTE_BITS, KEY_WORDS, Word, constants, inputs, words},
    },
    ironwood_joinsplit::{
        proof::preimages::known,
        tree::{ROOT_LIMB_BYTES, ROOT_LIMBS},
    },
};
use super::{CURVE_ID, FIELDS, INPUT_WORDS, InputNote};

/// The bits of a canonical field encoding. The last bit of its bytes is zero, or holds the
/// sign of a point.
pub(super) const CANONICAL_BITS: usize = Fp::NUM_BITS as usize;
const DIVERSIFIER_BYTES: usize = 11;
/// The note encryption cipher keeps block zero for its authentication key.
const NOTE_BLOCK: u32 = 1;

/// The cells that the binary relation shares with the Pallas relation for one input, in the
/// order that the parent module lists them.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Cells {
    /// The coordinates of the ephemeral key and of the shared secret, the extracted
    /// commitment, and `rho`.
    pub(crate) fields: [CellAddress; FIELDS],
    pub(super) words: [CellAddress; INPUT_WORDS],
    pub(super) root: [CellAddress; ROOT_LIMBS],
}

/// Hash every input, and add every BLAKE2b call that the Pallas relation captured.
///
/// Up to `word_additions` additions of each arity are word additions. They cost more bits,
/// for which the commitment needs room, and make verification faster.
pub(crate) fn compile(
    inputs: &[Cells],
    captured: &[CapturedHash],
    word_additions: usize,
) -> Result<BinaryCircuit, &'static str> {
    compile_in(
        BinaryCircuitBuilder::new(),
        inputs,
        captured,
        word_additions,
    )
}

/// The options of the binary circuit, with no word additions to take.
fn configured(circuit: BinaryCircuitBuilder) -> BinaryCircuitBuilder {
    circuit
        .with_block_digest()
        // The hashes repeat a few compressions many times. Build each
        // distinct one once.
        .with_compression_blocks()
        .with_constant_folding()
}

/// Announce the blocks of `list` to `blocks`, for [`compile_in`] to copy
/// in a builder that was given `blocks`: [`ahead::announce`] for the
/// blocks of this circuit.
#[cfg(feature = "multicore")]
pub(crate) fn announce(
    blocks: &PrebuiltBlocks,
    list: &[u8],
    announced: &mut dyn FnMut(PrebuiltBlock),
) {
    let builder = || configured(BinaryCircuitBuilder::new());
    ahead::announce(blocks, list, &compression_bodies(), builder, announced);
}

/// The list of the blocks that a builder with `record` built, in the order
/// that it came to them ([`ahead::block_list`]).
#[cfg(all(test, feature = "multicore"))]
pub(crate) fn block_list(record: &PrebuiltBlocks) -> Vec<u8> {
    ahead::block_list(&[record], &compression_bodies())
}

/// [`compile`] in `circuit`, a new builder, which may have blocks to copy.
pub(crate) fn compile_in(
    circuit: BinaryCircuitBuilder,
    inputs: &[Cells],
    captured: &[CapturedHash],
    word_additions: usize,
) -> Result<BinaryCircuit, &'static str> {
    let mut circuit = configured(circuit).with_word_additions(word_additions, word_additions);
    for cells in inputs {
        hash_input(&mut circuit, cells)?;
    }
    for hash in captured {
        hash.bind(&mut circuit)?;
    }
    circuit.build()
}

/// The cells that [`compile`] binds, each with the width of its binding.
pub(crate) fn bindings(inputs: &[Cells], captured: &[CapturedHash]) -> Vec<(CellAddress, usize)> {
    let mut bound = Vec::new();
    for cells in inputs {
        bound.extend(cells.fields.iter().map(|&cell| (cell, CANONICAL_BITS)));
        let limb = ROOT_LIMB_BYTES * BYTE_BITS;
        bound.extend(cells.root.iter().map(|&cell| (cell, limb)));
        // The value, and then the words of the digests.
        let widths = [L_VALUE]
            .into_iter()
            .chain(core::iter::repeat(u64::BITS as usize));
        bound.extend(cells.words.iter().copied().zip(widths));
    }
    bound.extend(captured.iter().flat_map(CapturedHash::bindings));
    bound
}

/// Decrypt the note of one input, and hash what the parent module lists.
fn hash_input(circuit: &mut BinaryCircuitBuilder, cells: &Cells) -> Result<(), &'static str> {
    // Binding every bit of a field element also makes its encoding canonical.
    let mut fields: [Vec<BinaryWire>; FIELDS] = array::from_fn(|_| Vec::new());
    for (field, &cell) in fields.iter_mut().zip(&cells.fields) {
        *field = inputs(circuit, CANONICAL_BITS)?;
        circuit.bind(cell, field)?;
        field.push(BinaryWire::constant(false));
    }
    let [mut epk, epk_y, mut secret, secret_y, cmx, rho] = fields;
    epk[CANONICAL_BITS] = epk_y[0].clone();
    secret[CANONICAL_BITS] = secret_y[0].clone();

    // Encrypt the note under the shared secret. Every Orchard note has the same lead byte.
    let diversifier = inputs(circuit, DIVERSIFIER_BYTES * BYTE_BITS)?;
    let value = inputs(circuit, L_VALUE)?;
    let rseed = inputs(circuit, KEY_BYTES * BYTE_BITS)?;
    let key: [_; KEY_WORDS / 2] = hash_unassigned(
        circuit,
        KDF_ORCHARD_PERSONALIZATION,
        &[&secret[..], &epk].concat(),
    )?;
    let key = words(&key.concat());
    let keystream: [Word; CIPHERTEXT_BYTES / size_of::<u32>()] =
        keystream(circuit, &key, NOTE_BLOCK)?;
    let plaintext = [
        &constants(&[NoteVersion::V2.lead_byte()]),
        &diversifier[..],
        &value,
        &rseed,
    ]
    .concat();
    let ciphertext = plaintext
        .into_iter()
        .zip(keystream.iter().flatten())
        .map(|(plaintext, keystream)| circuit.derive(plaintext.xor(keystream)?))
        .collect::<Result<Vec<_>, _>>()?;

    let (_, root) = root(
        circuit,
        Pool::Orchard,
        &[&cmx[..], &rho, &epk, &ciphertext].concat(),
    )?;
    let limbs = root.as_chunks::<{ ROOT_LIMB_BYTES * BYTE_BITS }>().0;
    for (&cell, limb) in cells.root.iter().zip(limbs) {
        circuit.bind(cell, limb)?;
    }

    // The words for the Pallas relation.
    let mut output = vec![value];
    for domain in [PSI_DOMAIN, RCM_DOMAIN] {
        let message = [&rseed[..], &constants(&[domain]), &rho].concat();
        let digest = hash(circuit, PRF_EXPAND_PERSONALIZATION, &message)?;
        output.extend(digest.map(Vec::from));
    }
    let domain = KEY_DIVERSIFICATION_PERSONALIZATION;
    let integers: [_; 2] = hash_to_field(circuit, domain, CURVE_ID, &diversifier)?;
    output.extend(integers.into_iter().flatten().map(Vec::from));
    if output.len() != cells.words.len() {
        return Err("each word of an input needs a cell");
    }
    for (&cell, word) in cells.words.iter().zip(&output) {
        circuit.bind(cell, word)?;
    }
    Ok(())
}

/// Encode the witness of one input in the order that [`hash_input`] allocates it.
pub(crate) fn witness_input(
    fvk: &FullViewingKey,
    input: &InputNote,
) -> Result<Vec<bool>, &'static str> {
    let note = known(input.note.as_ref())?;
    let epk = known(input.epk)?;
    let path = input.path.as_ref().ok_or("missing static tree path")?;
    let ivk = fvk.to_ivk(known(input.scope)?).prepare().raw_scalar();
    let secret = (epk * ivk).to_affine();
    let coordinates = |point: pallas::Affine| {
        let coordinates = point.coordinates().into_option();
        coordinates.ok_or("the ephemeral key is the identity")
    };
    let (epk, secret) = (coordinates(epk)?, coordinates(secret)?);
    let fields: [Fp; FIELDS] = [
        *epk.x(),
        *epk.y(),
        *secret.x(),
        *secret.y(),
        ExtractedNoteCommitment::from(note.commitment()).inner(),
        note.rho().into_inner(),
    ];

    let mut bits = Vec::new();
    for field in fields {
        bits.extend(message_bits(&field.to_repr()).take(CANONICAL_BITS));
    }
    bits.extend(message_bits(note.recipient().diversifier().as_array()));
    bits.extend(message_bits(&note.value().to_bytes()));
    bits.extend(message_bits(note.rseed().as_bytes()));
    bits.extend(message_bits(&path.position.to_le_bytes()).take(DEPTH));
    for sibling in &path.siblings {
        bits.push(sibling.is_some());
        bits.extend(message_bits(&sibling.unwrap_or_default()));
    }
    Ok(bits)
}
