//! The whole key switch validity statement: random claims that are true or false in one
//! place, and mutations of assigned values.

use std::{string::String, vec, vec::Vec};

use hinoki::{CellAddress, testing::AdviceTrace};
use proptest::strategy::Strategy;

use super::{
    super::super::{
        ironwood_joinsplit::{
            InputNote, OutputNote,
            tests::{
                claims::Claim,
                generators::{Edit, Shape, arb_edits, arb_shape},
                mutations::{edit_public, follow_cells},
                reference::{ReferenceClaim, prf_expand},
                wallet::{SIGHASH, Wallet},
            },
        },
        testing::{
            Assignment, MutationAdapter, Statement, agree, coverage::Coverage, on_random_claims,
            preimages,
        },
    },
    *,
};
use crate::{
    backend::{
        ff::{Field, PrimeField},
        halo2_gadgets::utilities::hinoki::blake2b::binary::CapturedHash,
    },
    hardware_wallet::{KEY_BYTES, KEY_COMMITMENT_EXTRA_BYTES},
    keys::{FullViewingKey, Scope},
};

const N: usize = KEY_SWITCH_INPUTS;
const M: usize = KEY_SWITCH_OUTPUTS;
const ROW_LOG: u32 = row_log(N, M);
/// The domain byte of the commitment is after its trapdoor, and the keys follow.
const KEYS: core::ops::Range<usize> = KEY_BYTES + 1..KEY_BYTES + 1 + 3 * KEY_BYTES;

/// The key, and the cells that say what a key switch claims.
struct Setup {
    key: KeySwitchValidityKey,
    hashes: Vec<CapturedHash>,
    leaves: [[CellAddress; 2]; N],
}

impl Setup {
    fn new() -> Self {
        let config = KeySwitchValidity::configure(&mut ConstraintSystem::default());
        let circuit = KeySwitchValidity::unknown();
        let lengths = preimages_lengths();
        let layout =
            Layout::<N>::discover(ROW_LOG, &circuit, &config.join_split, Some(&lengths)).unwrap();
        Self {
            key: KeySwitchValidityKey::new().unwrap(),
            hashes: layout.hashes,
            leaves: layout.leaves,
        }
    }
}

fn preimages_lengths() -> Vec<usize> {
    super::preimages::validity_lengths()
}

/// One JoinSplit of a key switch, and what it takes to judge it.
struct Switch<'a> {
    setup: &'a Setup,
    owner: FullViewingKey,
    shape: Shape,
    edit: Edit,
    claim: Claim<N, M>,
    circuit: KeySwitchValidity,
}

impl<'a> Switch<'a> {
    fn new(setup: &'a Setup, shape: &Shape, edit: Edit) -> Self {
        let owner = Wallet::new().fvk;
        let claim = Claim::new(&owner, shape, edit);
        let notes = Claim::new(&owner, shape, edit).notes;
        Self {
            setup,
            shape: shape.clone(),
            edit,
            circuit: circuit(&claim.fvk, notes),
            owner,
            claim,
        }
    }

    fn statement(&self) -> Statement<'_, KeySwitchValidity, &Self> {
        // Only the lengths of the preimages matter. Their bits follow the cells.
        let blank: Vec<_> = (preimages_lengths().into_iter())
            .map(|length| vec![0; length])
            .collect();
        let inputs = (self.setup.key.recipe).witness_inputs(&self.claim.paths, &blank, &[]);
        let [low, high] = [0, 16].map(|start| {
            Fp::from_u128(u128::from_le_bytes(
                SIGHASH[start..start + 16].try_into().unwrap(),
            ))
        });
        let mut instance = self.claim.instance(&[low, high]);
        // The words of the commitment follow the cells too.
        instance.push(vec![Fp::ZERO; DIGEST_WORDS]);
        Statement {
            key: &self.setup.key.key,
            row_log: ROW_LOG,
            circuit: &self.circuit,
            instance,
            inputs: inputs.unwrap(),
            adapter: self,
        }
    }

    fn reference_claim<'b>(
        &'b self,
        calls: &'b [Vec<u8>],
        instance: &'b [Vec<Fp>],
        scopes: Option<&'b [Scope; N]>,
    ) -> ReferenceClaim<'b, N, M> {
        ReferenceClaim {
            internal_rivk: &calls[0],
            notes: &calls[1..calls.len() - 1],
            paths: &self.claim.paths,
            scopes,
            instance,
        }
    }

    /// Whether the JoinSplit is what its public inputs say, under the keys that the public
    /// commitment is to.
    fn holds(
        &self,
        calls: &[Vec<u8>],
        instance: &[Vec<Fp>],
        scopes: Option<&[Scope; N]>,
    ) -> Result<(), String> {
        let keys = self.reference_claim(calls, instance, scopes).holds()?;
        let opening = calls.last().expect("the commitment");
        if opening[KEYS] != keys {
            return Err("the commitment is to other keys".into());
        }
        let digest = prf_expand(opening);
        let words =
            (digest.as_chunks::<8>().0.iter()).map(|word| Fp::from(u64::from_le_bytes(*word)));
        if !words.eq(instance.last().expect("the commitment").iter().copied()) {
            return Err("the public commitment is another one".into());
        }
        Ok(())
    }
}

fn circuit(fvk: &FullViewingKey, notes: ([InputNote; N], [OutputNote; M])) -> KeySwitchValidity {
    let extra = KeyCommitmentExtra::from_bytes([3; KEY_COMMITMENT_EXTRA_BYTES]);
    let trapdoor = KeyCommitmentTrapdoor::from_bytes([4; KEY_BYTES]);
    KeySwitchValidity::new(fvk, &extra, &trapdoor, notes)
}

impl MutationAdapter<KeySwitchValidity> for &Switch<'_> {
    fn circuit(&self, trace: &AdviceTrace) -> Option<KeySwitchValidity> {
        let leaves =
            (self.setup.leaves).map(|leaf| leaf.map(|cell| trace.value(cell).expect("a leaf")));
        let claim = || Claim::new(&self.owner, &self.shape, self.edit);
        let notes = follow_cells(claim, trace.instance(), &leaves)?;
        Some(circuit(&self.claim.fvk, notes))
    }

    fn instance(&self, trace: &AdviceTrace, instance: &mut [Vec<Fp>]) {
        let calls = preimages(trace, &self.setup.hashes);
        let balance = self.reference_claim(&calls, instance, None).balance();
        instance[2][0] = balance;
        edit_public(self.edit, instance);
    }
}

#[test]
fn the_constraints_take_a_key_switch_exactly_if_it_is_true() {
    let setup = Setup::new();
    let switches = (arb_edits().into_iter())
        .map(|edit| (arb_shape(N, M), edit).boxed())
        .collect();
    on_random_claims(7, switches, |(shape, edit)| {
        let switch = Switch::new(&setup, &shape, edit);
        let (Assignment { trace, instance }, verdict) =
            switch.statement().check(None).into_checked();

        let calls = preimages(&trace, &setup.hashes);
        // The message is bound by the transcript, and no constraint reads it.
        let claim = switch.holds(&calls, &instance, Some(&switch.claim.scopes));
        agree(&verdict, &claim)
    });
}

#[test]
fn a_key_switch_accepts_only_mutations_that_leave_it_true() {
    let setup = Setup::new();
    let mut inputs = vec![0; N];
    inputs[..3].copy_from_slice(&[9, 5, 3]);
    let shape = Shape {
        seed: 1,
        inputs,
        outputs: vec![3; M],
    };
    let switch = Switch::new(&setup, &shape, Edit::Nothing);
    let report = switch
        .statement()
        .check_mutations(16, |site, trace, instance| {
            let calls = preimages(trace, &setup.hashes);
            if let Err(error) = switch.holds(&calls, instance, None) {
                panic!("the constraints accept a false key switch, after mutating {site}: {error}");
            }
        });
    report.assert_coverage(Coverage {
        rejected_sites: &[
            "Sinsemilla generator",
            "ak",
            "binary BLAKE2b digest word",
            "canonical limb",
            "complement limb",
            "computed root limb",
            "decomposition bit",
            "diversified base",
            "encoded nibble",
            "field element",
            "inverse",
            "limb carry",
            "nk",
            "offset signed balance",
            "packed word",
            "quotient limb",
            "remainder limb",
            "rivk_ext",
            "running sum",
            "selected fixed point",
            "symbol",
        ],
        partially_rejected_sites: &[],
        accepted_sites: &["preimage nibble"],
        untested_sites: &[],
    });
}
