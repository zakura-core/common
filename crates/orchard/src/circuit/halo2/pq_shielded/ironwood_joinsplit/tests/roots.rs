//! Full-width anchor encoding and conditional membership equality checks.

use alloc::{vec, vec::Vec};

use crate::backend::ff::{Field, PrimeField};
use crate::backend::halo2_proofs::{
    circuit::{Layouter, SimpleFloorPlanner, Value},
    dev::MockProver,
    plonk::{Circuit, ConstraintSystem, Error},
};
use proptest::prelude::*;

use crate::{
    NoteVersion,
    note::{ExtractedNoteCommitment, Rho, testing::arb_note},
    value::NoteValue,
};

use super::super::{
    FIELD_BYTES, Fp, RootConfig, assign_free_advice,
    tree::{
        DEPTH, DIGEST_BYTES, Digest, LEAF_LAYER, LegacyLeaf, MissingLeftSibling, PERSONALIZATION,
        ROOT_LIMB_BYTES, ROOT_LIMBS, RecoveryAnchor, RecoveryPath, RecoveryTree,
    },
};

/// Enough rows for the value witness, all root limbs, and the equality gate.
const ROOT_TEST_ROW_LOG: u32 = 4;
/// Keep these cheap gate checks broad without repeating the full recovery layout.
const ROOT_TEST_CASES: u32 = 32;

#[derive(Clone, Debug)]
struct RootFixture {
    value: u64,
    path: RecoveryPath,
}

impl Circuit<Fp> for RootFixture {
    type Config = RootConfig;
    type FloorPlanner = SimpleFloorPlanner;

    fn without_witnesses(&self) -> Self {
        self.clone()
    }

    fn configure(meta: &mut ConstraintSystem<Fp>) -> Self::Config {
        let primary = meta.instance_column();
        meta.enable_equality(primary);
        let computed = meta.advice_column();
        meta.enable_equality(computed);
        let columns = core::array::from_fn(|_| meta.advice_column());
        for column in columns {
            meta.enable_equality(column);
        }
        RootConfig::configure(meta, primary, computed, columns)
    }

    fn synthesize(
        &self,
        config: Self::Config,
        mut layouter: impl Layouter<Fp>,
    ) -> Result<(), Error> {
        let value = assign_free_advice(
            layouter.namespace(|| "note value"),
            config.value,
            Value::known(Fp::from(self.value)),
        )?;
        config.bind(
            layouter.namespace(|| "recovery root"),
            Value::known(self.path.native_root().ok_or(Error::Synthesis)?),
            &value,
        )
    }
}

fn arb_root_fixture() -> impl Strategy<Value = RootFixture> {
    (
        any::<u64>(),
        prop::array::uniform::<_, { 2 * FIELD_BYTES }>(any::<u8>()),
        prop::array::uniform::<_, DEPTH>(any::<Digest>()),
        any::<u32>(),
    )
        .prop_map(|(value, leaf, siblings, position)| RootFixture {
            value,
            path: RecoveryPath {
                leaf,
                siblings: siblings.map(Some),
                position,
            },
        })
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(ROOT_TEST_CASES))]

    #[test]
    fn root_limbs_preserve_all_anchor_bits(root in any::<Digest>()) {
        let limbs = RecoveryAnchor { root }.limbs();
        let recovered: Vec<_> = limbs.into_iter()
            .flat_map(|limb| limb.to_repr()[..ROOT_LIMB_BYTES].to_vec())
            .collect();
        prop_assert_eq!(&recovered[..DIGEST_BYTES], &root);
        prop_assert!(recovered[DIGEST_BYTES..].iter().all(|byte| *byte == 0));
        for limb in limbs {
            prop_assert!(limb.to_repr()[ROOT_LIMB_BYTES..].iter().all(|byte| *byte == 0));
        }
    }

    #[test]
    fn paths_require_the_leaf_at_the_requested_position(
        // Three leaves exercise both populated siblings and an empty sibling.
        notes in prop::array::uniform3(arb_note(NoteValue::ZERO, NoteVersion::V3)),
    ) {
        let leaves = notes.each_ref().map(LegacyLeaf::from);
        let tree = RecoveryTree::build(leaves).unwrap();
        for (position, leaf) in leaves.into_iter().enumerate() {
            let position = position as u32;
            let path = tree.path(position, leaf).unwrap();
            prop_assert_eq!(path.position, position);
            prop_assert_eq!(path.siblings[0].is_some(), position != 2);
            prop_assert!(path.siblings[1].is_some());
            prop_assert!(path.siblings[2..].iter().all(Option::is_none));
            prop_assert_eq!(path.leaf, leaf.encoded());
            prop_assert_eq!(path.native_root().unwrap(), tree.anchor().root);
            for other in leaves {
                if other != leaf {
                    prop_assert!(tree.path(position, other).is_none());
                }
            }
        }
        prop_assert!(tree.path(leaves.len() as u32, leaves[0]).is_none());
    }

    #[test]
    fn native_path_preserves_recovery_hash_conventions(circuit in arb_root_fixture()) {
        // Rebuild the path directly from its wire encoding, independently of the
        // native helpers.
        let pos = circuit.path.position;
        let params = |layer: u8, start: u32| {
            let address = u64::from(layer) | (u64::from(start) << u32::BITS);
            let mut params = blake2s_simd::Params::new();
            params.personal(&PERSONALIZATION).salt(&address.to_le_bytes());
            params
        };
        let mut expected = params(LEAF_LAYER, pos).hash(&circuit.path.leaf);
        for (level, sibling) in circuit.path.siblings.iter().enumerate() {
            let width = 1u64 << (level + 1);
            let start = (u64::from(pos) / width * width) as u32;
            let mut hasher = params(level as u8, start).to_state();
            let sibling = sibling.as_ref().unwrap();
            if pos >> level & 1 == 0 {
                hasher.update(expected.as_bytes()).update(sibling);
            } else {
                hasher.update(sibling).update(expected.as_bytes());
            }
            expected = hasher.finalize();
        }
        prop_assert_eq!(&circuit.path.native_root().unwrap(), expected.as_bytes());
    }

    #[test]
    fn root_limbs_are_conditional_on_nonzero_value(mut circuit in arb_root_fixture()) {
        let anchor = RecoveryAnchor { root: circuit.path.native_root().unwrap() }.limbs();
        // Every nonzero value must bind each root limb, not just their sum.
        circuit.value = circuit.value.max(1);
        MockProver::run(ROOT_TEST_ROW_LOG, &circuit, vec![anchor.to_vec()])
            .unwrap().assert_satisfied();
        for limb in 0..ROOT_LIMBS {
            let mut changed = anchor;
            changed[limb] += Fp::ONE;
            prop_assert!(MockProver::run(ROOT_TEST_ROW_LOG, &circuit, vec![changed.to_vec()])
                .unwrap().verify().is_err());
            circuit.value = 0;
            MockProver::run(ROOT_TEST_ROW_LOG, &circuit, vec![changed.to_vec()])
                .unwrap().assert_satisfied();
            circuit.value = 1;
        }
    }
}

/// The leaves of a tree of three notes.
fn three_leaves() -> [LegacyLeaf; 3] {
    [3, 4, 5].map(|byte| {
        let commitment = ExtractedNoteCommitment::from_bytes(&[byte; 32]).unwrap();
        LegacyLeaf::from_parts(commitment, Rho::from_bytes(&[2; 32]).unwrap())
    })
}

/// At every level a left child may lack its sibling and a right child may not.
#[test]
fn a_path_needs_every_sibling_on_the_left() {
    let leaf = three_leaves()[0];
    for level in 0..DEPTH {
        let mut siblings = [Some([9; DIGEST_BYTES]); DEPTH];
        siblings[level] = None;
        let on_the_right = 1 << level;
        assert_eq!(
            RecoveryPath::new(on_the_right, leaf, siblings).unwrap_err(),
            MissingLeftSibling
        );
        assert!(RecoveryPath::new(!on_the_right, leaf, siblings).is_ok());
    }
}

/// A wallet that builds a path from siblings names the position itself. The siblings of
/// a leaf lead to the anchor from that leaf's position and from no other.
#[test]
fn a_path_leads_to_the_anchor_only_from_its_own_position() {
    let leaves = three_leaves();
    let tree = RecoveryTree::build(leaves).unwrap();
    for (index, leaf) in (0u32..).zip(leaves) {
        let siblings = tree.path(index, leaf).unwrap().siblings;
        // Every position in the tree, and the same place in the tree's other half.
        for position in [0, 1, 2, 3, index | 1 << 31] {
            let path = RecoveryPath::new(position, leaf, siblings);
            let leads_to_anchor = path.is_ok_and(|path| path.root() == tree.anchor());
            assert_eq!(leads_to_anchor, position == index);
        }
    }
}
