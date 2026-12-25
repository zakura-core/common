//! Deterministic witnesses for the tests and the benchmark.

use alloc::string::String;
use core::fmt;

use jubjub::{ExtendedPoint, Fr, SubgroupPoint};
use rand::{SeedableRng, rngs::StdRng};
use sapling::{
    Note as SaplingNote, PaymentAddress, Rseed,
    keys::{Diversifier, ExpandedSpendingKey, FullViewingKey, OutgoingViewingKey, ViewingKey},
    note_encryption::{SaplingDomain, sapling_note_encryption},
    value::NoteValue as SaplingValue,
    zip32::ExtendedSpendingKey,
};
use zcash_note_encryption::Domain;
use zip32::ChildIndex;

use crate::backend::ff::PrimeField;
use crate::backend::group::Curve;
use crate::{
    Note, NoteVersion,
    builder::testing::arb_spendable_note,
    hardware_wallet::KEY_BYTES,
    note::{ExtractedNoteCommitment, RandomSeed},
    value::{NoteValue, ValueSum},
};
use hinoki::HinokiProof;
use proptest::{
    strategy::{Strategy, ValueTree},
    test_runner::{Config, RngAlgorithm, TestRng, TestRunner},
};

use super::super::{
    gadget::{
        NOTES,
        static_tree::{CIPHERTEXT_BYTES, Pool, StaticLeaf, StaticTree},
    },
    ironwood_join_split::{FIELD_BYTES, OutputNote, SIGHASH_BYTES, tree::RecoveryAnchor},
};
use super::native::{AFTER_ZIP_212, BEFORE_ZIP_212, DIVERSIFIER_BYTES, InputNote, SpendAuthority};
use super::{Instance, SaplingToIronwood, output_rho, proof::SaplingRecoveryKey};

pub(super) const FIXTURE_INPUTS: [u64; NOTES] = [9, 5];
pub(super) const FIXTURE_OUTPUTS: [u64; NOTES] = [7, 6];
/// The index of the child whose notes the fixture recovers.
const CHILD: u32 = 5;
const HARDENED: u32 = 1 << 31;

/// A spend authority, with the address and the nullifier deriving key of each note that
/// the fixture sends under it.
pub(super) struct Keys {
    pub(super) authority: SpendAuthority,
    pub(super) recipients: [(PaymentAddress, SubgroupPoint); NOTES],
}

/// An address of a viewing key, with its nullifier deriving key.
pub(super) fn recipient(vk: &ViewingKey) -> (PaymentAddress, SubgroupPoint) {
    // The statement takes any diversifier that hashes to a point.
    let address = (0..)
        .find_map(|byte| vk.to_payment_address(Diversifier([byte; DIVERSIFIER_BYTES])))
        .unwrap();
    (address, vk.nk.0)
}

/// The parent's extended spending key of [`child_keys`].
pub(super) fn parent() -> ExtendedSpendingKey {
    ExtendedSpendingKey::master(&[7; KEY_BYTES])
}

/// The keys of a hardened child of [`parent`], with its external and its internal
/// address. The two share `ask`, and differ in `nk`.
pub(super) fn child_keys() -> Keys {
    let parent = parent();
    let bytes = parent.to_bytes();
    let part = |start: usize| -> [u8; KEY_BYTES] {
        bytes[start..start + KEY_BYTES].try_into().expect("a part")
    };
    let child = parent.derive_child(ChildIndex::hardened(CHILD));
    Keys {
        authority: SpendAuthority::Zip32 {
            chain_code: part(9),
            ask: Fr::from_repr(part(41)).unwrap(),
            nsk: Fr::from_repr(part(73)).unwrap(),
            ovk: part(105),
            dk: part(137),
            index: HARDENED | CHILD,
        },
        recipients: [child.derive_internal(), child]
            .map(|key| recipient(&key.to_diversifiable_full_viewing_key().fvk().vk)),
    }
}

/// The keys of a spending key that ZIP 32 did not derive, with one address.
pub(super) fn spending_key_keys() -> Keys {
    let sk = [3; KEY_BYTES];
    let expsk = ExpandedSpendingKey::from_spending_key(&sk);
    let vk = FullViewingKey::from_expanded_spending_key(&expsk).vk;
    Keys {
        authority: SpendAuthority::SpendingKey(sk),
        recipients: [recipient(&vk); NOTES],
    }
}

/// A Sapling note of the fixture, and what the static tree keeps of it.
pub(super) struct Sent {
    pub(super) note: SaplingNote,
    pub(super) leaf: StaticLeaf,
    /// The key that derives the nullifier of the note.
    pub(super) nk: SubgroupPoint,
}

/// Send `value` to `recipient` as Sapling does.
fn send((address, nk): (PaymentAddress, SubgroupPoint), value: u64, rseed: Rseed) -> Sent {
    let note = SaplingNote::from_parts(address, SaplingValue::from_raw(value), rseed);
    // A note from before ZIP 212 has a random ephemeral key.
    let mut rng = StdRng::seed_from_u64(value);
    let ovk = OutgoingViewingKey([0; KEY_BYTES]);
    let encryption = sapling_note_encryption(Some(ovk), note.clone(), [0; 512], &mut rng);
    let ciphertext = encryption.encrypt_note_plaintext();
    let leaf = StaticLeaf {
        cmx: note.cmu().to_bytes(),
        epk: SaplingDomain::epk_bytes(encryption.epk()).0,
        ciphertext: ciphertext[..CIPHERTEXT_BYTES].try_into().unwrap(),
    };
    Sent { note, leaf, nk }
}

/// The notes of the fixture with the given values: one from before ZIP 212, and one with a
/// derived `rcm`.
pub(super) fn sent(keys: &Keys, values: [u64; NOTES]) -> [Sent; NOTES] {
    let [first, second] = keys.recipients;
    [
        send(
            first,
            values[0],
            Rseed::BeforeZip212(Fr::from(0x21).square()),
        ),
        send(second, values[1], Rseed::AfterZip212([0x22; KEY_BYTES])),
    ]
}

/// The private inputs that recover `sent` at the leaf at `position` of `tree`.
fn input(sent: &Sent, tree: &StaticTree, position: u32) -> InputNote {
    let (lead_byte, rseed) = match sent.note.rseed() {
        Rseed::BeforeZip212(rcm) => (BEFORE_ZIP_212, rcm.to_repr()),
        Rseed::AfterZip212(rseed) => (AFTER_ZIP_212, *rseed),
    };
    // Any point whose multiple by the cofactor is the key will do.
    let eighth = Fr::from(8).invert().unwrap();
    InputNote {
        pre_nk: (ExtendedPoint::from(sent.nk) * eighth).to_affine(),
        lead_byte,
        diversifier: sent.note.recipient().diversifier().0,
        value: sent.note.value().inner(),
        rseed,
        path: tree.path(position).unwrap(),
    }
}

/// Recover two Sapling notes with the given values under the keys of a ZIP 32 child, one
/// at its internal address, from a tree with a third note before them.
pub(super) fn fixture(
    inputs: [u64; NOTES],
    outputs: [u64; NOTES],
) -> (SaplingToIronwood, Instance) {
    fixture_with(child_keys(), inputs, outputs, |_| {}, |_| {})
}

/// A recovery as [`fixture`] builds it, under `keys`. After the notes were sent,
/// `change_leaves` changes the leaves of the tree, and `change_inputs` what the prover
/// claims of the notes.
pub(super) fn fixture_with(
    keys: Keys,
    inputs: [u64; NOTES],
    outputs: [u64; NOTES],
    change_leaves: impl FnOnce(&mut [StaticLeaf; NOTES + 1]),
    change_inputs: impl FnOnce(&mut [InputNote; NOTES]),
) -> (SaplingToIronwood, Instance) {
    let notes = sent(&keys, inputs);
    let other = send(keys.recipients[0], 1, Rseed::AfterZip212([0x23; KEY_BYTES]));
    // The last leaf has no sibling, and the path of the one before it has a sibling on
    // either side.
    let mut leaves = [other.leaf, notes[0].leaf, notes[1].leaf];
    change_leaves(&mut leaves);
    let tree = StaticTree::build(Pool::Sapling, leaves.to_vec()).unwrap();
    let mut inputs: [InputNote; NOTES] =
        core::array::from_fn(|index| input(&notes[index], &tree, index as u32 + 1));
    change_inputs(&mut inputs);
    let ak = keys.authority.ak();
    let nullifiers = inputs
        .each_ref()
        .map(|input| input.open(&ak).unwrap().nullifier);
    let balance = inputs.iter().map(|input| input.value).sum::<u64>() as i64;
    let pre_quantum = matches!(keys.authority, SpendAuthority::Underived(_));
    let (circuit, commitments) = recover(keys.authority, inputs, nullifiers, outputs);
    let instance = Instance {
        anchor: RecoveryAnchor { root: tree.root() },
        nullifiers,
        commitments,
        pre_quantum,
        sighash: [0x5a; SIGHASH_BYTES],
        sapling_balance: ValueSum::from_raw(balance),
        ironwood_balance: ValueSum::from_raw(-(outputs.iter().sum::<u64>() as i64)),
    };
    (circuit, instance)
}

/// The circuit that recovers `inputs` into Ironwood notes with the values `outputs`, and
/// the commitments of those notes. Each takes its `rho` from one of `nullifiers`.
pub(super) fn recover(
    authority: SpendAuthority,
    inputs: [InputNote; NOTES],
    nullifiers: [[u8; FIELD_BYTES]; NOTES],
    outputs: [u64; NOTES],
) -> (SaplingToIronwood, [ExtractedNoteCommitment; NOTES]) {
    let mut runner = TestRunner::new_with_rng(
        Config::default(),
        TestRng::deterministic_rng(RngAlgorithm::ChaCha),
    );
    let outputs: [Note; NOTES] = core::array::from_fn(|index| {
        let (_, note, _, _) =
            arb_spendable_note(NoteValue::from_raw(outputs[index]), NoteVersion::V3)
                .new_tree(&mut runner)
                .unwrap()
                .current();
        let rho = output_rho(&nullifiers[index]).unwrap();
        let rseed = RandomSeed::from_bytes(*note.rseed().as_bytes(), &rho).unwrap();
        Note::from_parts(note.recipient(), note.value(), rho, rseed, NoteVersion::V3).unwrap()
    });
    let circuit =
        SaplingToIronwood::new(authority, inputs, outputs.each_ref().map(OutputNote::known))
            .expect("the statement holds for the inputs");
    (circuit, outputs.map(|note| note.commitment().into()))
}

/// A two-input, two-output recovery from Sapling and its compiled key.
pub struct SaplingRecoveryBenchmarkFixture {
    circuit: SaplingToIronwood,
    instance: Instance,
    key: SaplingRecoveryKey,
}

impl fmt::Debug for SaplingRecoveryBenchmarkFixture {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SaplingRecoveryBenchmarkFixture")
            .finish_non_exhaustive()
    }
}

impl SaplingRecoveryBenchmarkFixture {
    /// Prepare the compiled key and the witness.
    pub fn build() -> Self {
        let (circuit, instance) = fixture(FIXTURE_INPUTS, FIXTURE_OUTPUTS);
        let key = SaplingRecoveryKey::from_circuit(&circuit).expect("compile SaplingToIronwood");
        Self {
            circuit,
            instance,
            key,
        }
    }

    /// Arithmetic opening columns and total columns in the commitment grid.
    pub fn opening_columns(&self) -> (usize, usize) {
        self.key.key.opening_columns()
    }

    /// Size of the masked commitment domain in packed words.
    pub fn packed_words(&self) -> usize {
        self.key.key.packed_words()
    }

    /// Synthesize the witness and generate a proof.
    pub fn prove(&self) -> Result<HinokiProof, String> {
        self.key.prove(&self.circuit, &self.instance)
    }

    /// Decode a proof and verify it against the public inputs.
    pub fn decode_and_verify(&self, bytes: &[u8]) -> bool {
        self.key
            .decode_and_verify(&self.instance.to_halo2_instance(), bytes)
    }
}
