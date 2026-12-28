//! The hashes of the key derivation and of the Sapling inputs, over binary wires, with
//! the selections and the comparisons of the statement.

use alloc::vec::Vec;
use core::slice;

use jubjub::{AffinePoint, Fq, Fr};
use sapling::{
    constants::{
        CRH_IVK_PERSONALIZATION, GH_FIRST_BLOCK, KEY_DIVERSIFICATION_PERSONALIZATION,
        PRF_NF_PERSONALIZATION,
    },
    note_encryption::KDF_SAPLING_PERSONALIZATION,
};

use crate::backend::ff::{Field, PrimeField};
#[cfg(feature = "multicore")]
use crate::backend::halo2_gadgets::utilities::hinoki::blake2b::binary::compression_bodies;
use crate::backend::halo2_gadgets::utilities::hinoki::{
    blake2b::binary::{CapturedHash, hash_256s, hash_256s_at, hash_unassigned, message_bits},
    chacha20::keystream,
    edwards::{FIXED_WINDOW, VARIABLE_WINDOW},
    foreign_field::{LIMB_WIDTHS, LIMBS, VALUE_BITS},
};
use crate::hardware_wallet::KEY_BYTES;
use crate::note::PRF_EXPAND_PERSONALIZATION;
use hinoki::{BinaryCircuit, BinaryCircuitBuilder, BinaryWire, CellAddress};
#[cfg(feature = "multicore")]
use hinoki::{PrebuiltBlock, PrebuiltBlocks};

#[cfg(feature = "multicore")]
use super::super::ahead;

use super::super::{
    gadget::{
        NOTES,
        static_tree::{CIPHERTEXT_BYTES, DEPTH, Pool, root},
        wires::{BYTE_BITS, Word, constants, inputs, words},
    },
    ironwood_joinsplit::{FIELD_BYTES, WORD_BITS, proof::LIMIT_BITS, tree::ROOT_LIMB_BYTES},
};
use super::native::{
    AFTER_ZIP_212, ASK_DOMAIN, BEFORE_ZIP_212, DIVERSIFIER_BYTES, DUMMY_NF_PERSONALIZATION,
    IVK_BITS, InputNote, Opened, RCM_DOMAIN, SCALAR_BITS, SpendAuthority, ZIP32_ASK_DOMAIN,
    ZIP32_CHILD_DOMAIN,
};

const KEY_BITS: usize = KEY_BYTES * BYTE_BITS;
/// The bits of a hardened child index below its hardened bit.
const INDEX_BITS: usize = u32::BITS as usize - 1;
/// The note encryption cipher keeps block zero for its authentication key.
const NOTE_BLOCK: u32 = 1;

/// The cells that the binary relation shares with the Pallas relation, by region, in the
/// order in which the circuit assigns them.
pub(super) struct Cells {
    pub(super) coordinates: Vec<[CellAddress; LIMBS]>,
    pub(super) variable_digits: Vec<CellAddress>,
    pub(super) fixed_digits: Vec<CellAddress>,
    pub(super) words: Vec<CellAddress>,
    pub(super) nullifiers: Vec<CellAddress>,
    pub(super) roots: Vec<CellAddress>,
    pub(super) limit: CellAddress,
    pub(super) conditions: CellAddress,
}

/// The relation as it is built: the cells that it has still to bind, and the conditions
/// that have to hold.
struct Relation<'a> {
    circuit: BinaryCircuitBuilder,
    coordinates: slice::Iter<'a, [CellAddress; LIMBS]>,
    variable_digits: slice::Iter<'a, CellAddress>,
    fixed_digits: slice::Iter<'a, CellAddress>,
    words: slice::Iter<'a, CellAddress>,
    nullifiers: slice::Iter<'a, CellAddress>,
    roots: slice::Iter<'a, CellAddress>,
    conditions: Vec<BinaryWire>,
}

/// Derive the key, open both inputs, and add every BLAKE2b call that the Pallas relation
/// captured.
///
/// Every addition is a word addition, as in OrchardRecovery. They cost more bits, for
/// which this circuit has room in its commitment, and make verification faster.
pub(super) fn compile(
    cells: &Cells,
    captured: &[CapturedHash],
) -> Result<BinaryCircuit, &'static str> {
    compile_in(BinaryCircuitBuilder::new(), cells, captured)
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
pub(super) fn announce(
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
pub(super) fn block_list(record: &PrebuiltBlocks) -> Vec<u8> {
    ahead::block_list(&[record], &compression_bodies())
}

/// [`compile`] in `circuit`, a new builder, which may have blocks to copy.
pub(super) fn compile_in(
    circuit: BinaryCircuitBuilder,
    cells: &Cells,
    captured: &[CapturedHash],
) -> Result<BinaryCircuit, &'static str> {
    let mut relation = Relation {
        circuit: configured(circuit).with_word_additions(usize::MAX, usize::MAX),
        coordinates: cells.coordinates.iter(),
        variable_digits: cells.variable_digits.iter(),
        fixed_digits: cells.fixed_digits.iter(),
        words: cells.words.iter(),
        nullifiers: cells.nullifiers.iter(),
        roots: cells.roots.iter(),
        conditions: Vec::new(),
    };
    let (underived, ak) = relation.derive_ak()?;
    let mut values = Vec::with_capacity(NOTES);
    while relation.coordinates.len() != 0 {
        values.push(relation.open(&ak)?);
    }
    relation.limit_underived(cells.limit, &underived, &values)?;
    let unbound = relation.variable_digits.len()
        + relation.fixed_digits.len()
        + relation.words.len()
        + relation.nullifiers.len()
        + relation.roots.len();
    if unbound != 0 {
        return Err("the binary relation leaves cells of an input unbound");
    }

    let Relation {
        mut circuit,
        conditions,
        ..
    } = relation;
    let mut hold = BinaryWire::constant(true);
    for condition in &conditions {
        hold = circuit.and(&hold, condition)?;
    }
    bind_derived(&mut circuit, cells.conditions, &[hold])?;
    for hash in captured {
        hash.bind(&mut circuit)?;
    }
    circuit.build()
}

/// The cells that [`compile`] binds, each with the width of its binding.
pub(super) fn bindings(cells: &Cells, captured: &[CapturedHash]) -> Vec<(CellAddress, usize)> {
    let mut bound = vec![(cells.limit, LIMIT_BITS), (cells.conditions, 1)];
    for coordinate in &cells.coordinates {
        bound.extend(coordinate.iter().copied().zip(LIMB_WIDTHS));
    }
    for (cells, width) in [
        (&cells.variable_digits, VARIABLE_WINDOW),
        (&cells.fixed_digits, FIXED_WINDOW),
        (&cells.words, WORD_BITS),
    ] {
        bound.extend(cells.iter().map(|&cell| (cell, width)));
    }
    // A root comes in whole limbs. A nullifier is 256 bits, so its last limb
    // is short.
    let limb = ROOT_LIMB_BYTES * BYTE_BITS;
    bound.extend(cells.roots.iter().map(|&cell| (cell, limb)));
    let digest = FIELD_BYTES * BYTE_BITS;
    let widths = (0..digest.div_ceil(limb)).map(|i| limb.min(digest - i * limb));
    bound.extend(cells.nullifiers.iter().copied().zip(widths.cycle()));
    bound.extend(captured.iter().flat_map(CapturedHash::bindings));
    bound
}

/// Allocate a slot for each of `bits` in turn, and bind them to `cell`.
fn bind_derived(
    circuit: &mut BinaryCircuitBuilder,
    cell: CellAddress,
    bits: &[BinaryWire],
) -> Result<(), &'static str> {
    let bits = bits
        .iter()
        .map(|bit| circuit.assign(bit.clone(), None))
        .collect::<Result<Vec<_>, _>>()?;
    circuit.bind(cell, &bits)
}

/// The next cell of a region.
fn next<T: Copy>(cells: &mut slice::Iter<'_, T>) -> Result<T, &'static str> {
    let cell = cells.next().copied();
    cell.ok_or("the Pallas relation has too few cells for the binary relation")
}

/// The complement of a wire.
fn not(wire: &BinaryWire) -> Result<BinaryWire, &'static str> {
    wire.clone().xor(&BinaryWire::constant(true))
}

/// `yes` where `condition` holds, and `no` elsewhere.
fn select(
    circuit: &mut BinaryCircuitBuilder,
    condition: &BinaryWire,
    yes: &[BinaryWire],
    no: &[BinaryWire],
) -> Result<Vec<BinaryWire>, &'static str> {
    yes.iter()
        .zip(no)
        .map(|(yes, no)| {
            let chosen = circuit.and(condition, &yes.clone().xor(no)?)?;
            circuit.derive(chosen.xor(no)?)
        })
        .collect()
}

/// The bits of the byte `yes` where `condition` holds, and of `no` elsewhere. Only the bits
/// in which the two differ depend on the condition.
fn select_byte(condition: &BinaryWire, yes: u8, no: u8) -> Result<Vec<BinaryWire>, &'static str> {
    message_bits(&[yes])
        .zip(message_bits(&[no]))
        .map(|(yes, no)| {
            let bit = BinaryWire::constant(no);
            if yes == no {
                Ok(bit)
            } else {
                bit.xor(condition)
            }
        })
        .collect()
}

/// Whether the integer of `bits`, least significant first, is at most that of `max`, in
/// little-endian order.
fn at_most(
    circuit: &mut BinaryCircuitBuilder,
    bits: &[BinaryWire],
    max: &[u8; FIELD_BYTES],
) -> Result<BinaryWire, &'static str> {
    let mut at_most = BinaryWire::constant(true);
    for (bit, max) in bits.iter().zip(message_bits(max)) {
        at_most = if max {
            // Smaller here, or as before.
            not(&circuit.and(bit, &not(&at_most)?)?)?
        } else {
            circuit.and(&not(bit)?, &at_most)?
        };
    }
    Ok(at_most)
}

/// The sum of two integers of as many bits, with one more bit for its carry.
fn add(
    circuit: &mut BinaryCircuitBuilder,
    left: &[BinaryWire],
    right: &[BinaryWire],
) -> Result<Vec<BinaryWire>, &'static str> {
    let mut carry = BinaryWire::constant(false);
    let mut sum = Vec::with_capacity(left.len() + 1);
    for (left, right) in left.iter().zip(right) {
        sum.push(circuit.derive(left.clone().xor(right)?.xor(&carry)?)?);
        let majority = circuit.and(&left.clone().xor(&carry)?, &right.clone().xor(&carry)?)?;
        carry = circuit.derive(majority.xor(&carry)?)?;
    }
    sum.push(carry);
    Ok(sum)
}

/// The sum, modulo the order of Jubjub's subgroup, of two scalars below it.
fn add_scalars(
    circuit: &mut BinaryCircuitBuilder,
    left: &[BinaryWire],
    right: &[BinaryWire],
) -> Result<Vec<BinaryWire>, &'static str> {
    let max = (-Fr::ONE).to_repr();
    let sum = add(circuit, left, right)?;
    let below = at_most(circuit, &sum, &max)?;
    // The order, taken from a power of two, is the complement of the largest scalar.
    let complement: Vec<_> = message_bits(&max)
        .take(sum.len())
        .map(|bit| BinaryWire::constant(!bit))
        .collect();
    let reduced = add(circuit, &sum, &complement)?;
    select(
        circuit,
        &below,
        &sum[..SCALAR_BITS],
        &reduced[..SCALAR_BITS],
    )
}

impl Relation<'_> {
    /// The next `count` inputs of the circuit.
    fn inputs(&mut self, count: usize) -> Result<Vec<BinaryWire>, &'static str> {
        inputs(&mut self.circuit, count)
    }

    /// Bind the limbs of the next coordinate to `bits`, which have to be below the
    /// modulus of Jubjub's base field.
    fn bind_coordinate(&mut self, bits: &[BinaryWire]) -> Result<(), &'static str> {
        let mut rest = bits;
        for (cell, width) in next(&mut self.coordinates)?.into_iter().zip(LIMB_WIDTHS) {
            let (limb, others) = rest.split_at(width);
            rest = others;
            self.circuit.bind(cell, limb)?;
        }
        let canonical = at_most(&mut self.circuit, bits, &(-Fq::ONE).to_repr())?;
        self.conditions.push(canonical);
        Ok(())
    }

    /// The next coordinate of the Pallas relation, as inputs.
    fn coordinate(&mut self) -> Result<Vec<BinaryWire>, &'static str> {
        let bits = self.inputs(VALUE_BITS)?;
        self.bind_coordinate(&bits)?;
        Ok(bits)
    }

    /// The encoding of the next point of the Pallas relation: `v`, and then the sign of
    /// `u`.
    fn point(&mut self) -> Result<Vec<BinaryWire>, &'static str> {
        let u = self.coordinate()?;
        let mut encoding = self.coordinate()?;
        encoding.push(u[0].clone());
        Ok(encoding)
    }

    /// Bind the next digits of `window` bits to `bits`, with zeros after them.
    fn digits(&mut self, window: usize, bits: &[BinaryWire]) -> Result<(), &'static str> {
        for digit in bits.chunks(window) {
            let mut digit = digit.to_vec();
            digit.resize(window, BinaryWire::constant(false));
            let cells = if window == VARIABLE_WINDOW {
                &mut self.variable_digits
            } else {
                &mut self.fixed_digits
            };
            bind_derived(&mut self.circuit, next(cells)?, &digit)?;
        }
        Ok(())
    }

    /// Give the Pallas relation the hash that a scalar reduces, and take the scalar back.
    fn scalar(&mut self, hash: &[BinaryWire]) -> Result<Vec<BinaryWire>, &'static str> {
        for word in hash.chunks(WORD_BITS) {
            bind_derived(&mut self.circuit, next(&mut self.words)?, word)?;
        }
        let scalar = self.inputs(FIELD_BYTES * BYTE_BITS)?;
        for word in scalar.chunks(WORD_BITS) {
            self.circuit.bind(next(&mut self.words)?, word)?;
        }
        Ok(scalar[..SCALAR_BITS].to_vec())
    }

    /// Derive `ask` in one of two ways, or take any `ask` if the prover sets the bit that
    /// this returns, which [`Self::limit_underived`] restricts. Return the encoding of `ak`
    /// after it.
    fn derive_ak(&mut self) -> Result<(BinaryWire, Vec<BinaryWire>), &'static str> {
        let underived = self.circuit.input()?;
        let from_spending_key = self.circuit.input()?;
        let sk = self.inputs(KEY_BITS)?;
        let [ask, nsk, ovk, dk, chain_code] = [(); 5].map(|()| self.inputs(KEY_BITS));
        let (ask, nsk) = (ask?, nsk?);
        let mut index = self.inputs(INDEX_BITS)?;
        index.push(BinaryWire::constant(true));
        // Checked in both derivations. One from a spending key is free to take zeros here.
        for scalar in [&ask, &nsk] {
            let canonical = at_most(&mut self.circuit, scalar, &(-Fr::ONE).to_repr())?;
            self.conditions.push(canonical);
        }

        // One step of ZIP 32 from the parent's key.
        let parent = [
            &chain_code?[..],
            &constants(&[ZIP32_CHILD_DOMAIN]),
            &ask,
            &nsk,
            &ovk?,
            &dk?,
            &index,
        ]
        .concat();
        let i: [_; 8] = hash_unassigned(&mut self.circuit, PRF_EXPAND_PERSONALIZATION, &parent)?;
        let i_l = i.concat();

        // One hash gives `ask` in both derivations.
        let circuit = &mut self.circuit;
        let key = select(circuit, &from_spending_key, &sk, &i_l[..KEY_BITS])?;
        let zip32 = not(&from_spending_key)?;
        let domain = select_byte(&zip32, ZIP32_ASK_DOMAIN, ASK_DOMAIN)?;
        let message = [key, domain].concat();
        let hash: [_; 8] = hash_unassigned(circuit, PRF_EXPAND_PERSONALIZATION, &message)?;
        let reduced = self.scalar(&hash.concat())?;
        let circuit = &mut self.circuit;
        let addend = ask[..SCALAR_BITS]
            .iter()
            .map(|bit| circuit.and(bit, &zip32))
            .collect::<Result<Vec<_>, _>>()?;
        let derived = add_scalars(circuit, &reduced, &addend)?;
        // Nothing else depends on the parent's key if `ask` is not derived, so its `ask`
        // holds the one that the prover has.
        let ask = select(circuit, &underived, &ask[..SCALAR_BITS], &derived)?;
        self.digits(FIXED_WINDOW, &ask)?;
        Ok((underived, self.point()?))
    }

    /// Refuse an `ask` that is not derived unless the values of the inputs, whose total the
    /// Pallas relation makes the balance, total at most the limit in the cell `limit`.
    fn limit_underived(
        &mut self,
        limit: CellAddress,
        underived: &BinaryWire,
        values: &[Vec<BinaryWire>],
    ) -> Result<(), &'static str> {
        let [first, second] = values else {
            return Err("the limit is on the total of two inputs");
        };
        let bits = self.inputs(LIMIT_BITS)?;
        self.circuit.bind(limit, &bits)?;
        let total = add(&mut self.circuit, first, second)?;
        // The total is over the limit when its sum with the limit's complement carries.
        let mut complement = bits.iter().map(not).collect::<Result<Vec<_>, _>>()?;
        complement.resize(total.len(), BinaryWire::constant(true));
        let sum = add(&mut self.circuit, &total, &complement)?;
        let refused = self.circuit.and(underived, &sum[total.len()])?;
        self.conditions.push(not(&refused)?);
        Ok(())
    }

    /// Open the note of one input under the key that `ak` encodes, and return its value.
    fn open(&mut self, ak: &[BinaryWire]) -> Result<Vec<BinaryWire>, &'static str> {
        let nk = self.point()?;
        let message = [ak, &nk].concat();
        let ivk = hash_256s(&mut self.circuit, CRH_IVK_PERSONALIZATION, &message)?.concat();
        self.digits(VARIABLE_WINDOW, &ivk[..IVK_BITS])?;

        // Decrypt the note under the shared secret.
        let epk = self.point()?;
        let secret = self.point()?;
        let before_zip_212 = self.circuit.input()?;
        let diversifier = self.inputs(DIVERSIFIER_BYTES * BYTE_BITS)?;
        let value = self.inputs(u64::BITS as usize)?;
        let rseed = self.inputs(KEY_BITS)?;
        let circuit = &mut self.circuit;
        let key: [_; KEY_BITS / WORD_BITS] = hash_unassigned(
            circuit,
            KDF_SAPLING_PERSONALIZATION,
            &[&secret[..], &epk].concat(),
        )?;
        let keystream: [Word; CIPHERTEXT_BYTES / size_of::<u32>()] =
            keystream(circuit, &words(&key.concat()), NOTE_BLOCK)?;
        // The lead byte is one of two.
        let lead_byte = select_byte(&before_zip_212, BEFORE_ZIP_212, AFTER_ZIP_212)?;
        let plaintext = [&lead_byte[..], &diversifier, &value, &rseed].concat();
        let ciphertext = plaintext
            .into_iter()
            .zip(keystream.iter().flatten())
            .map(|(plaintext, keystream)| circuit.derive(plaintext.xor(keystream)?))
            .collect::<Result<Vec<_>, _>>()?;

        // The hash of the diversifier encodes a point, whose multiple by the cofactor is
        // the diversified base.
        let message = [&constants(GH_FIRST_BLOCK)[..], &diversifier].concat();
        let hashed = hash_256s(circuit, KEY_DIVERSIFICATION_PERSONALIZATION, &message)?;
        let hashed = hashed.concat();
        let u = self.coordinate()?;
        self.bind_coordinate(&hashed[..VALUE_BITS])?;
        self.conditions
            .push(not(&u[0].clone().xor(&hashed[VALUE_BITS])?)?);
        let g_d = self.point()?;
        let pk_d = self.point()?;

        // `rcm` is the `rseed` field itself before ZIP 212, and a hash of it after.
        let circuit = &mut self.circuit;
        let message = [&rseed[..], &constants(&[RCM_DOMAIN])].concat();
        let hash: [_; 8] = hash_unassigned(circuit, PRF_EXPAND_PERSONALIZATION, &message)?;
        let mut field = rseed.clone();
        field.resize(2 * KEY_BITS, BinaryWire::constant(false));
        let integer = select(circuit, &before_zip_212, &field, &hash.concat())?;
        let in_range = at_most(circuit, &rseed, &(-Fr::ONE).to_repr())?;
        let out_of_range = circuit.and(&before_zip_212, &not(&in_range)?)?;
        self.conditions.push(not(&out_of_range)?);
        self.circuit.bind(next(&mut self.words)?, &value)?;
        let rcm = self.scalar(&integer)?;

        // Old note commitment integrity.
        let personalization = [true; FIXED_WINDOW].map(BinaryWire::constant);
        let message = [&personalization[..], &value, &g_d, &pk_d].concat();
        self.digits(FIXED_WINDOW, &message)?;
        self.digits(FIXED_WINDOW, &rcm)?;
        let mut cmu = self.coordinate()?;
        cmu.push(BinaryWire::constant(false));

        let leaf = [&cmu[..], &epk, &ciphertext].concat();
        let (position, root) = root(&mut self.circuit, Pool::Sapling, &leaf)?;
        for limb in root.chunks(ROOT_LIMB_BYTES * BYTE_BITS) {
            self.circuit.bind(next(&mut self.roots)?, limb)?;
        }

        // Nullifier integrity. An input without a value takes `DUMMY_NF_PERSONALIZATION`,
        // which has the first half of the other.
        self.digits(FIXED_WINDOW, &position)?;
        let rho = self.point()?;
        let message = [&nk[..], &rho].concat();
        let no_value = at_most(&mut self.circuit, &value, &[0; FIELD_BYTES])?;
        let (domain, note) = PRF_NF_PERSONALIZATION.split_at(size_of::<u32>());
        let mut varying = Vec::new();
        for (dummy, note) in DUMMY_NF_PERSONALIZATION[domain.len()..].iter().zip(note) {
            varying.extend(select_byte(&no_value, *dummy, *note)?);
        }
        let domain = domain.try_into().expect("half a personalization");
        let varying = varying.try_into().expect("half a personalization");
        let nullifier = hash_256s_at(&mut self.circuit, domain, &varying, &message)?;
        let nullifier = nullifier.concat();
        // The last limb is short, as that of an anchor is.
        for limb in nullifier.chunks(ROOT_LIMB_BYTES * BYTE_BITS) {
            self.circuit.bind(next(&mut self.nullifiers)?, limb)?;
        }
        Ok(value)
    }
}

/// The bits of a coordinate.
fn coordinate_bits(coordinate: Fq) -> impl Iterator<Item = bool> {
    let bytes = coordinate.to_repr();
    (0..VALUE_BITS).map(move |bit| bytes[bit / BYTE_BITS] >> (bit % BYTE_BITS) & 1 != 0)
}

/// The coordinates of a point, as [`Relation::point`] takes them.
fn point_bits(point: &AffinePoint) -> impl Iterator<Item = bool> {
    coordinate_bits(point.get_u()).chain(coordinate_bits(point.get_v()))
}

/// Encode the witness of the key derivation in the order that [`Relation::derive_ak`]
/// allocates it.
pub(super) fn witness_keys(authority: &SpendAuthority) -> Vec<bool> {
    let mut parts = [[0; KEY_BYTES]; 6];
    let mut index = 0;
    match authority {
        SpendAuthority::SpendingKey(sk) => parts[0] = *sk,
        SpendAuthority::Zip32 {
            ask,
            nsk,
            ovk,
            dk,
            chain_code,
            index: child,
        } => {
            parts[1..].copy_from_slice(&[ask.to_repr(), nsk.to_repr(), *ovk, *dk, *chain_code]);
            index = *child;
        }
        SpendAuthority::Underived(ask) => parts[1] = ask.to_repr(),
    }
    let mut bits = vec![
        matches!(authority, SpendAuthority::Underived(_)),
        matches!(authority, SpendAuthority::SpendingKey(_)),
    ];
    bits.extend(message_bits(parts.as_flattened()));
    bits.extend(message_bits(&index.to_le_bytes()).take(INDEX_BITS));
    let (hash, _) = authority.ask();
    bits.extend(message_bits(&Fr::from_bytes_wide(&hash).to_repr()));
    bits.extend(point_bits(&authority.ak()));
    bits
}

/// Encode the limit as [`Relation::limit_underived`] allocates it.
pub(super) fn witness_limit(limit: u64) -> impl Iterator<Item = bool> {
    (0..LIMIT_BITS).map(move |bit| limit >> bit & 1 != 0)
}

/// Encode the witness of one input in the order that [`Relation::open`] allocates it.
pub(super) fn witness_input(input: &InputNote, opened: &Opened) -> Vec<bool> {
    let mut bits = Vec::new();
    for point in [&opened.nk, &opened.epk, &opened.secret] {
        bits.extend(point_bits(point));
    }
    bits.push(input.lead_byte == BEFORE_ZIP_212);
    bits.extend(message_bits(&input.diversifier));
    bits.extend(message_bits(&input.value.to_le_bytes()));
    bits.extend(message_bits(&input.rseed));
    bits.extend(coordinate_bits(opened.hashed.get_u()));
    bits.extend(point_bits(&opened.g_d));
    bits.extend(point_bits(&opened.pk_d));
    bits.extend(message_bits(&opened.rcm.to_repr()));
    bits.extend(coordinate_bits(opened.cm.get_u()));
    bits.extend(message_bits(&input.path.position.to_le_bytes()).take(DEPTH));
    for sibling in &input.path.siblings {
        bits.push(sibling.is_some());
        bits.extend(message_bits(&sibling.unwrap_or_default()));
    }
    bits.extend(point_bits(&opened.rho));
    bits
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Whether the one condition that `build` adds to a relation holds for the inputs
    /// `bits`.
    fn holds(build: impl FnOnce(&mut Relation<'_>), bits: &[bool]) -> bool {
        let coordinates = [[(0, 0), (0, 1), (0, 2), (0, 3)]];
        let mut relation = Relation {
            circuit: BinaryCircuitBuilder::new(),
            coordinates: coordinates.iter(),
            variable_digits: [].iter(),
            fixed_digits: [].iter(),
            words: [].iter(),
            nullifiers: [].iter(),
            roots: [].iter(),
            conditions: Vec::new(),
        };
        build(&mut relation);
        let Relation {
            mut circuit,
            conditions,
            ..
        } = relation;
        let [condition] = &conditions[..] else {
            panic!("the relation has one condition");
        };
        let condition = circuit.assign(condition.clone(), None).unwrap();
        let slot = circuit.wire_index(&condition).unwrap();
        circuit.build().unwrap().evaluate(bits).unwrap()[slot]
    }

    /// Whether the relation takes the bits of `integer` as a coordinate.
    fn is_coordinate(integer: [u8; FIELD_BYTES]) -> bool {
        let bits: Vec<_> = message_bits(&integer).take(VALUE_BITS).collect();
        let build = |relation: &mut Relation<'_>| {
            relation.coordinate().unwrap();
        };
        holds(build, &bits)
    }

    /// Whether the relation takes inputs of `values` under `limit`, from a key that is
    /// `underived` or not.
    fn is_authorized(underived: bool, values: [u64; NOTES], limit: u64) -> bool {
        let mut bits = vec![underived];
        for value in values {
            bits.extend(message_bits(&value.to_le_bytes()));
        }
        bits.extend(witness_limit(limit));
        let build = |relation: &mut Relation<'_>| {
            let underived = relation.circuit.input().unwrap();
            let values = [(); NOTES].map(|()| relation.inputs(u64::BITS as usize).unwrap());
            relation
                .limit_underived((1, 0), &underived, &values)
                .unwrap();
        };
        holds(build, &bits)
    }

    #[test]
    fn only_an_underived_key_is_held_to_the_limit() {
        let largest = i64::MAX as u64;
        for (values, limit, within) in [
            ([0, 0], 0, true),
            ([1, 0], 0, false),
            ([0, 1], 0, false),
            ([9, 5], 14, true),
            ([9, 5], 13, false),
            ([largest, 0], largest, true),
            ([largest, 1], largest, false),
            // The total has one more bit than a value.
            ([u64::MAX, 1], largest, false),
            ([u64::MAX; NOTES], largest, false),
        ] {
            assert_eq!(is_authorized(true, values, limit), within, "{values:?}");
            assert!(is_authorized(false, values, limit), "{values:?}");
        }
    }

    #[test]
    fn a_coordinate_is_below_the_modulus() {
        let largest = (-Fq::ONE).to_repr();
        assert!(is_coordinate(largest));
        // The modulus encodes zero a second time, and so gives a point a second hash.
        let mut modulus = largest;
        modulus[0] += 1;
        assert!(!is_coordinate(modulus));
    }
}
