//! The hashes of the Orchard inputs, over binary wires.

use alloc::vec::Vec;
use core::array;

use crate::backend::ff::PrimeField;
use crate::backend::group::Curve;
use crate::backend::halo2_gadgets::utilities::hinoki::{
    blake2b::binary::{
        CapturedHash, hash, hash_256s_at, hash_256s_node_at, hash_unassigned, message_bits,
    },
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

use super::super::{
    gadget::{
        NOTES,
        prf_expand::{PSI_DOMAIN, RCM_DOMAIN},
        static_tree::{CIPHERTEXT_BYTES, DEPTH, LEAF_LAYER, Pool, domain},
    },
    ironwood_join_split::{
        proof::preimages::known,
        tree::{DIGEST_BYTES, ROOT_LIMB_BYTES, ROOT_LIMBS},
    },
};
use super::{CURVE_ID, FIELDS, INPUT_WORDS, InputNote, OUTPUT_RHO_DOMAIN, OUTPUT_RHO_POOL_BYTES};

const BYTE_BITS: usize = u8::BITS as usize;
/// The width of a word of ChaCha20.
const WORD_BITS: usize = u32::BITS as usize;
/// The words of the key of the note ciphertext.
const KEY_WORDS: usize = KEY_BYTES / size_of::<u32>();
/// The bits of a canonical field encoding. The last bit of its bytes is zero, or holds the
/// sign of a point.
pub(super) const CANONICAL_BITS: usize = Fp::NUM_BITS as usize;
const DIVERSIFIER_BYTES: usize = 11;
/// The note encryption cipher keeps block zero for its authentication key.
const NOTE_BLOCK: u32 = 1;

/// One 32-bit word.
type Word = [BinaryWire; WORD_BITS];

/// The cells that the binary relation shares with the Pallas relation for one input, in the
/// order that the parent module lists them.
#[derive(Clone, Copy, Debug)]
pub(super) struct Cells {
    pub(super) fields: [CellAddress; FIELDS],
    pub(super) words: [CellAddress; INPUT_WORDS],
    pub(super) root: [CellAddress; ROOT_LIMBS],
}

/// Hash both inputs, and add every BLAKE2b call that the Pallas relation captured.
///
/// Every addition is a word addition. They cost more bits, for which this circuit has room
/// in its commitment, and make verification faster.
pub(super) fn compile(
    inputs: &[Cells; NOTES],
    captured: &[CapturedHash],
) -> Result<BinaryCircuit, &'static str> {
    let mut circuit = BinaryCircuitBuilder::new()
        .with_constant_folding()
        .with_word_additions(usize::MAX, usize::MAX);
    for cells in inputs {
        hash_input(&mut circuit, cells)?;
    }
    for hash in captured {
        hash.bind(&mut circuit)?;
    }
    circuit.build()
}

fn inputs(
    circuit: &mut BinaryCircuitBuilder,
    count: usize,
) -> Result<Vec<BinaryWire>, &'static str> {
    (0..count).map(|_| circuit.input()).collect()
}

fn constants(bytes: &[u8]) -> Vec<BinaryWire> {
    message_bits(bytes).map(BinaryWire::constant).collect()
}

/// The words of a 32-byte string.
fn words(bits: &[BinaryWire]) -> [Word; KEY_WORDS] {
    array::from_fn(|word| array::from_fn(|bit| bits[word * WORD_BITS + bit].clone()))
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
    let [mut epk, epk_y, mut secret, secret_y, cmx, rho, nullifier] = fields;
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

    let mut root = root(circuit, &[&cmx[..], &epk, &ciphertext].concat())?;
    // The digest stops short of the last limb, and zeros fill it, as in the Ironwood tree.
    for _ in root.len()..ROOT_LIMBS * ROOT_LIMB_BYTES * BYTE_BITS {
        root.push(circuit.assign(BinaryWire::constant(false), None)?);
    }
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
    let mut message = constants(Pool::Orchard.name().as_bytes());
    message.resize(
        OUTPUT_RHO_POOL_BYTES * BYTE_BITS,
        BinaryWire::constant(false),
    );
    message.extend(nullifier);
    let [integer] = hash_to_field(circuit, OUTPUT_RHO_DOMAIN, CURVE_ID, &message)?;
    output.extend(integer.map(Vec::from));
    if output.len() != cells.words.len() {
        return Err("each word of an input needs a cell");
    }
    for (&cell, word) in cells.words.iter().zip(&output) {
        circuit.bind(cell, word)?;
    }
    Ok(())
}

/// The root of the static tree along a path from the leaf that holds `leaf`. The position of
/// the leaf says on which side of its sibling each node of the path is, and gives the
/// address of every hash.
fn root(
    circuit: &mut BinaryCircuitBuilder,
    leaf: &[BinaryWire],
) -> Result<Vec<BinaryWire>, &'static str> {
    let pool = Pool::Orchard;
    let mut position = Word::default();
    for bit in &mut position[..DEPTH] {
        *bit = circuit.input()?;
    }
    let mut node = hash_256s_at(circuit, domain(pool, LEAF_LAYER), &position, leaf)?.concat();
    for level in 0..DEPTH {
        // Clearing the bit leaves the position of the leftmost leaf below the parent.
        let is_right = core::mem::take(&mut position[level]);
        let has_sibling = circuit.input()?;
        // Either bit makes two children. If a right child could deny its sibling, the parent
        // would hash the sibling alone, and any leaf would have a path to the root.
        let either = [is_right.clone(), has_sibling.clone()];
        let has_right = circuit.assign(is_right.clone().xor(&has_sibling)?, Some(either))?;
        let mut sibling = inputs(circuit, DIGEST_BYTES * BYTE_BITS)?;
        for (node, sibling) in node.iter_mut().zip(&mut sibling) {
            let difference = circuit.derive(node.clone().xor(sibling)?)?;
            let swap = circuit.and(&difference, &is_right)?;
            *node = circuit.derive(node.clone().xor(&swap)?)?;
            *sibling = circuit.derive(sibling.clone().xor(&swap)?)?;
        }
        let children = [&node[..], &sibling];
        let domain = domain(pool, level as u8);
        node = hash_256s_node_at(circuit, domain, &position, children, &has_right)?.concat();
    }
    Ok(node)
}

/// Encode the witness of one input in the order that [`hash_input`] allocates it.
pub(super) fn witness_input(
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
        note.nullifier(fvk).inner(),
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
