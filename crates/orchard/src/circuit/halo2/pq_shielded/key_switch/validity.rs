//! The compiled key switch validity statement and its proofs.

use alloc::{collections::BTreeSet, string::String, vec, vec::Vec};
use core::fmt;

use crate::backend::halo2_gadgets::utilities::hinoki::blake2b::DIGEST_WORDS;
use crate::backend::halo2_proofs::plonk::{Circuit, ConstraintSystem};
use crate::backend::pasta_curves::pallas::Base as Fp;
#[cfg(not(feature = "multicore"))]
use hinoki::BinaryCircuitBuilder;
#[cfg(feature = "multicore")]
use hinoki::PrebuiltBlocks;
use hinoki::{HinokiKey, HinokiProof, InstanceShape, InstanceValue};

use self::statement::KeySwitchValidity;
#[cfg(feature = "multicore")]
use super::super::ahead::{Ahead, Early, part_builder};
use super::{
    super::ironwood_joinsplit::{
        BALANCE_ROW, Instance, JoinSplitWitness, SIGHASH_BYTES, primary_len,
        proof::{
            PRF_WORD_BUDGET, WIDE_FOLD_PROFILE, binary, distinct_nullifiers, instance_refs,
            layout::Layout, paths, preimages, shape_columns,
        },
        row_log,
        tree::ROOT_LIMBS,
    },
    authorization::KeySwitchAuthKey,
    hardware_wallet::{
        KEY_SWITCH_INPUTS, KEY_SWITCH_OUTPUTS, KeyCommitment, KeyCommitmentExtra,
        KeyCommitmentTrapdoor, commitment_preimage,
    },
    orchard::{Instance as KeySwitchOrchardInstance, KeySwitchOrchardKey},
    statement::commitment_words,
};
use crate::Proof;

mod statement;

/// Separates this statement's transcripts from the JoinSplit's and the key switch
/// authorization's. Not assigned yet.
const TRANSCRIPT_DOMAIN: &[u8] = b"zcash/ironwood-key-switch-validity/native-pallas/v1";

/// Pins what [`super::statement::KEY_DIGEST`] pins, for the validity statement.
const KEY_DIGEST: &[u8] =
    include_bytes!("../../../../circuit_data/circuit_description_ironwood_key_switch_validity");

/// The blocks of the statement's binary circuit that are built once and
/// copied: the list that [`binary::announce`] takes. A test keeps it the
/// list of the blocks that the circuit builds, in the order that
/// [`binary::block_list`] gives them.
///
/// The binary circuit is the longest chain of work in the key's build: one
/// thread that builds each kind of block and then copies it. With the list
/// the kinds are built beside it from the start, and it copies them all.
#[cfg(feature = "multicore")]
const BLOCKS: &[u8] =
    include_bytes!("../../../../circuit_data/binary_blocks_ironwood_key_switch_validity");

/// The notes and public values of a key switch's JoinSplits.
type Witness = JoinSplitWitness<KEY_SWITCH_INPUTS, KEY_SWITCH_OUTPUTS>;
type KeySwitchInstance = Instance<KEY_SWITCH_INPUTS, KEY_SWITCH_OUTPUTS>;

/// The compiled key switch validity statement, shared by provers and verifiers.
///
/// It proves an IronwoodJoinSplit with [`KEY_SWITCH_INPUTS`] inputs and
/// [`KEY_SWITCH_OUTPUTS`] outputs, whose inputs are under the keys that a
/// [`KeyCommitment`] commits to, without the spending key.
///
/// Experimental: the commitment's domain byte and the transcript domain are
/// placeholders until assigned, and Hinoki's complete soundness and zero-knowledge
/// analyses are still open.
pub struct KeySwitchValidityKey {
    key: HinokiKey,
    recipe: binary::Recipe,
}

impl fmt::Debug for KeySwitchValidityKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("KeySwitchValidityKey")
            .finish_non_exhaustive()
    }
}

impl KeySwitchValidityKey {
    /// Compiles the statement and checks it against the pinned key digest, so a prover
    /// and a verifier agree on the relation and its opening profile.
    pub fn new() -> Result<Self, String> {
        let key = Self::compile()?;
        if key.key.key_digest() != KEY_DIGEST {
            return Err("compiled key switch validity key differs from the pinned digest".into());
        }
        Ok(key)
    }

    /// Compiles the statement without checking the pinned digest.
    fn compile() -> Result<Self, String> {
        #[cfg(feature = "multicore")]
        {
            Self::compile_ahead(&PrebuiltBlocks::new(), BLOCKS)
        }
        #[cfg(not(feature = "multicore"))]
        Self::compile_with(|| {
            binary::paths::<KEY_SWITCH_INPUTS>(BinaryCircuitBuilder::new().with_constant_folding())
        })
    }

    /// [`Self::compile`], with the blocks of `list` built ahead in `blocks`
    /// on threads of their own, and the membership paths made beside the
    /// synthesis of the field circuit. Only the binary circuit waits for
    /// the paths, in an [`Early`].
    #[cfg(feature = "multicore")]
    fn compile_ahead(blocks: &PrebuiltBlocks, list: &[u8]) -> Result<Self, String> {
        let ahead = Ahead::default();
        // A part starts when the whole list is read: a block that it came
        // to before would not be one that it waits for.
        let paths = Early::new(|| {
            ahead.wait();
            binary::paths::<KEY_SWITCH_INPUTS>(part_builder(blocks))
        });
        std::thread::scope(|scope| {
            // As for a payment: the generators that the synthesis
            // multiplies are got ready beside it.
            if maybe_rayon::current_num_threads() > 1 {
                scope.spawn(super::super::ironwood_joinsplit::prepare_fixed_bases);
            }
            ahead.build_on(scope, |announced| binary::announce(blocks, list, announced));
            maybe_rayon::join(|| Self::compile_with(|| paths.take()), || paths.run()).0
        })
    }

    /// [`Self::compile`], asking `paths` for the membership paths when the
    /// binary circuit is built.
    fn compile_with(
        paths: impl FnOnce() -> Result<binary::Paths, &'static str> + Send,
    ) -> Result<Self, String> {
        let circuit = KeySwitchValidity::unknown();
        // Configured once, for finding the cells and for the key.
        let mut cs = ConstraintSystem::default();
        let config = KeySwitchValidity::configure(&mut cs);
        let lengths = preimages::validity_lengths();
        let k = const { row_log(KEY_SWITCH_INPUTS, KEY_SWITCH_OUTPUTS) };
        let (configured, config) = ((cs, config.clone()), &config.join_split);
        let layout = Layout::<KEY_SWITCH_INPUTS>::discover_configured(
            k,
            &circuit,
            configured,
            config,
            Some(&lengths),
        )?;
        let primary = primary_len(KEY_SWITCH_INPUTS, KEY_SWITCH_OUTPUTS);
        let mut columns = shape_columns(1, primary - ROOT_LIMBS, 0, BALANCE_ROW + 1);
        columns.push(vec![InstanceValue::Unsigned(u64::BITS as u8); DIGEST_WORDS]);
        // Compile the field circuit for these bindings while the binary
        // circuit is built.
        let bindings = binary::bindings(&layout.leaves, &layout.roots, &layout.hashes, None);
        let mut recipe = None;
        let key = super::keygen_options().compile_synthesized(
            layout.synthesized,
            TRANSCRIPT_DOMAIN,
            InstanceShape::new(columns),
            &bindings,
            || {
                let (binary, made) = binary::compile_after(
                    paths()?,
                    || None,
                    layout.leaves,
                    layout.roots,
                    &layout.hashes,
                    binary::Additions::Words(PRF_WORD_BUDGET),
                    None,
                )?;
                recipe = Some(made);
                Ok(binary)
            },
            WIDE_FOLD_PROFILE,
        )?;
        let recipe = recipe.expect("the key has the binary circuit of this recipe");
        Ok(Self { key, recipe })
    }

    /// Proves the JoinSplit of `witness` in a transaction with digest `sighash`, and
    /// that its viewing key and `extra` open `KeyCommitment::derive(fvk, extra, trapdoor)`.
    ///
    /// Every JoinSplit of the transaction takes the same `extra`, which
    /// [`KeyCommitmentExtra::for_key_switch`] gives from the first one's first nullifier.
    pub fn prove(
        &self,
        witness: &Witness,
        extra: &KeyCommitmentExtra,
        trapdoor: &KeyCommitmentTrapdoor,
        sighash: [u8; SIGHASH_BYTES],
    ) -> Result<Proof, String> {
        let fvk = witness.viewing_key();
        self.prove_circuit(
            &KeySwitchValidity::new(
                fvk,
                extra,
                trapdoor,
                witness.one_time_key(),
                witness.notes(),
            ),
            &preimages::capture_validity(witness, commitment_preimage(fvk, extra, trapdoor))?,
            &columns(
                &witness.instance(sighash),
                &KeyCommitment::derive(fvk, extra, trapdoor),
            ),
        )
        .map(|proof| Proof::new(proof.to_bytes()))
    }

    /// Proves as [`Self::prove`] does, retrying up to `max_attempts` times when
    /// an attempt ends in a retryable [`hinoki::PublicAbort`].
    pub fn prove_with_retries(
        &self,
        witness: &Witness,
        extra: &KeyCommitmentExtra,
        trapdoor: &KeyCommitmentTrapdoor,
        sighash: [u8; SIGHASH_BYTES],
        max_attempts: usize,
    ) -> Result<Proof, super::super::retry::ProveRetryError> {
        let fvk = witness.viewing_key();
        let circuit = KeySwitchValidity::new(
            fvk,
            extra,
            trapdoor,
            witness.one_time_key(),
            witness.notes(),
        );
        let preimages =
            preimages::capture_validity(witness, commitment_preimage(fvk, extra, trapdoor))
                .map_err(|err| super::super::retry::ProveRetryError::Failed(err.into()))?;
        let columns = columns(
            &witness.instance(sighash),
            &KeyCommitment::derive(fvk, extra, trapdoor),
        );
        super::super::retry::prove_with_retries(max_attempts, || {
            self.prove_circuit_checked(&circuit, &preimages, &columns)
                .map(|proof| Proof::new(proof.to_bytes()))
        })
    }

    /// Returns whether every proof of a key switch holds for one `commitment` and the
    /// digest of one transaction: `authorization`, that the hardware wallet knows the
    /// spending key behind `commitment` and approved the transaction, the validity proof of
    /// each of `join_splits`, that it spends notes under the same keys, and the proof of
    /// each of `recoveries`, that it spends old Orchard notes under them too. It rejects a
    /// key switch with no JoinSplit, or one that repeats a nullifier within a pool.
    ///
    /// It takes them together because neither a validity proof nor an OrchardRecovery proof
    /// alone authorizes anything: anyone with the viewing keys can make it.
    ///
    /// The caller must check that each anchor is a root of its pool's tree, that the digest
    /// is the transaction's and covers `commitment`, and that no nullifier is repeated in
    /// the rest of the transaction or the chain. It must also count the value balances of
    /// both pools in the transaction's.
    pub fn verify(
        &self,
        authorization_key: &KeySwitchAuthKey,
        orchard_key: &KeySwitchOrchardKey,
        commitment: &KeyCommitment,
        authorization: &[u8],
        join_splits: &[(&KeySwitchInstance, &Proof)],
        recoveries: &[(&KeySwitchOrchardInstance, &Proof)],
    ) -> bool {
        let Some(&(first, _)) = join_splits.first() else {
            return false;
        };
        let mut ironwood = BTreeSet::new();
        let mut orchard = BTreeSet::new();
        join_splits.iter().all(|(instance, _)| {
            instance.sighash == first.sighash
                && (instance.nullifiers.iter()).all(|nf| ironwood.insert(nf.to_bytes()))
        }) && recoveries.iter().all(|(instance, _)| {
            instance.sighash == first.sighash
                && (instance.nullifiers.iter()).all(|nf| orchard.insert(nf.to_bytes()))
        }) && authorization_key.verify_bytes(commitment, &first.sighash, authorization)
            && join_splits
                .iter()
                .all(|(instance, validity)| self.verify_validity(instance, commitment, validity))
            && recoveries.iter().all(|(instance, proof)| {
                orchard_key.decode_and_verify(&instance.columns(commitment), proof.as_ref())
            })
    }

    /// Returns whether `validity` alone holds, which doesn't authorize the key switch.
    fn verify_validity(
        &self,
        instance: &KeySwitchInstance,
        commitment: &KeyCommitment,
        validity: &Proof,
    ) -> bool {
        let columns = columns(instance, commitment);
        let instances = instance_refs(&columns);
        self.accepts(&instances)
            && HinokiProof::from_bytes(&self.key, validity.as_ref())
                .is_some_and(|proof| self.key.verify(&instances, &proof))
    }

    /// Proves with `preimages` as the binary trace's BLAKE2b inputs.
    fn prove_circuit(
        &self,
        circuit: &KeySwitchValidity,
        preimages: &[Vec<u8>],
        columns: &[Vec<Fp>],
    ) -> Result<HinokiProof, String> {
        self.prove_circuit_checked(circuit, preimages, columns)
            .map_err(String::from)
    }

    /// Proves with `preimages`, preserving retryable public aborts.
    fn prove_circuit_checked(
        &self,
        circuit: &KeySwitchValidity,
        preimages: &[Vec<u8>],
        columns: &[Vec<Fp>],
    ) -> Result<HinokiProof, hinoki::ProveError> {
        let instances = instance_refs(columns);
        if !self.accepts(&instances) {
            return Err(hinoki::ProveError::Failed(
                "invalid key switch validity public inputs".into(),
            ));
        }
        let paths = paths(&circuit.inputs).map_err(hinoki::ProveError::Failed)?;
        let inputs = self
            .recipe
            .witness_inputs(&paths, preimages, &[])
            .map_err(|err| hinoki::ProveError::Failed(err.into()))?;
        self.key
            .prove_circuit_with_binary(circuit, &instances, &inputs)
    }

    fn accepts(&self, instances: &[&[Fp]]) -> bool {
        distinct_nullifiers::<KEY_SWITCH_INPUTS>(instances) && self.key.accepts_instance(instances)
    }
}

/// The public columns: the JoinSplit's, then the commitment's words.
fn columns(instance: &KeySwitchInstance, commitment: &KeyCommitment) -> Vec<Vec<Fp>> {
    let mut columns = instance.to_halo2_instance();
    columns.push(commitment_words(commitment));
    columns
}

#[cfg(all(test, feature = "test-rigidity"))]
mod statement_tests;

#[cfg(test)]
mod tests {
    use std::fs;

    #[cfg(feature = "multicore")]
    use super::super::super::ahead::built_in_a_small_pool;

    use super::{
        super::{
            super::ironwood_joinsplit::{
                NULLIFIER_ROW, OutputNote, PRIMARY_COLUMN, SIGHASH_COLUMN,
            },
            authorization::KeySwitchAuthProof,
        },
        *,
    };
    #[cfg(feature = "test-rigidity")]
    use crate::backend::halo2_gadgets::utilities::hinoki::rigidity::{self, Lie};
    use crate::{
        NoteVersion,
        backend::{
            ff::{Field, PrimeField},
            halo2_proofs::{
                circuit::Value,
                dev::{FailureLocation, MockProver, VerifyFailure},
                plonk::Any,
            },
            pasta_curves::pallas::Scalar,
        },
        hardware_wallet::{KEY_COMMITMENT_EXTRA_BYTES, TrapdoorSecret},
        keys::{FullViewingKey, Scope, SpendingKey},
        note::{Note, Nullifier, PRF_EXPAND_PERSONALIZATION, Rho},
        note_encryption::testing::fake_compact_action,
        pq_shielded::{
            KeySwitchOrchardWitness, OrchardRecoveryTree,
            ironwood_joinsplit::tests::wallet::{REFUND, SIGHASH, Wallet},
            stored,
        },
        value::{NoteValue, ValueSum},
    };

    /// Where `ak` starts in the hash input of `C`, after the trapdoor and the domain byte.
    const AK_BYTE: usize = 33;
    const ROW_LOG: u32 = row_log(KEY_SWITCH_INPUTS, KEY_SWITCH_OUTPUTS);

    /// The `extra` of a key switch whose first JoinSplit is `first`, and the trapdoor that
    /// the wallet of `sk` derives from it.
    fn opening(sk: &SpendingKey, first: &Witness) -> (KeyCommitmentExtra, KeyCommitmentTrapdoor) {
        let extra = KeyCommitmentExtra::for_key_switch(&first.nullifiers()[0]);
        let trapdoor = TrapdoorSecret::from_spending_key(sk).trapdoor(&extra);
        (extra, trapdoor)
    }

    /// Spends one of the wallet's external notes, with dummies in the other inputs, and
    /// returns the notes that it spends. The internal incoming viewing key hashes the
    /// bytes of `ak`, `nk` and `rivk_ext`, so a second encoding of one of them changes it,
    /// and no input here is under it.
    fn external_spend(wallet: &mut Wallet) -> (Witness, [Note; KEY_SWITCH_INPUTS]) {
        let inputs = core::array::from_fn(|index| match index {
            0 => wallet.input(0),
            _ => Witness::dummy_input(&wallet.fvk, &mut wallet.rng),
        });
        let notes = inputs.each_ref().map(|(note, _)| *note);
        (wallet.spend(inputs, 1).unwrap(), notes)
    }

    // As for a payment: a generator that a key did not prepare would be
    // worked out by the synthesis, which the key waits for.
    #[cfg(feature = "multicore")]
    #[test]
    fn the_statement_multiplies_only_the_generators_that_a_key_prepares() {
        use crate::backend::halo2_gadgets::ecc::chip::CompleteCurveConfig;
        super::super::super::ironwood_joinsplit::prepare_fixed_bases();
        let circuit = KeySwitchValidity::unknown();
        let config = KeySwitchValidity::configure(&mut ConstraintSystem::default());
        let lengths = preimages::validity_lengths();
        let k = const { row_log(KEY_SWITCH_INPUTS, KEY_SWITCH_OUTPUTS) };
        let prepared = CompleteCurveConfig::multiplications_prepared_here();
        Layout::<KEY_SWITCH_INPUTS>::discover(k, &circuit, &config.join_split, Some(&lengths))
            .unwrap();
        assert_eq!(
            CompleteCurveConfig::multiplications_prepared_here(),
            prepared
        );
    }

    /// The key is built where its parts build their own blocks, which is
    /// where a part that entered the pool could wait for itself
    /// ([`built_in_a_small_pool`]).
    #[cfg(feature = "multicore")]
    #[test]
    fn a_key_whose_parts_build_their_own_blocks_is_built() {
        let key = || KeySwitchValidityKey::compile_ahead(&PrebuiltBlocks::new(), &[]);
        for digest in built_in_a_small_pool(4, move || key().unwrap().key.key_digest()) {
            assert_eq!(digest, KEY_DIGEST);
        }
    }

    /// [`BLOCKS`] is the list of the blocks that the binary circuit builds,
    /// in the order it comes to them. A list that is not costs time and
    /// changes no key. To write it anew, run this with
    /// `ORCHARD_CIRCUIT_TEST_GENERATE_NEW_PROOF` set.
    #[cfg(feature = "multicore")]
    #[test]
    fn the_blocks_built_ahead_are_the_blocks_of_the_circuit() {
        let record = PrebuiltBlocks::recording();
        let key = KeySwitchValidityKey::compile_ahead(&record, &[]).unwrap();
        assert_eq!(key.key.key_digest(), KEY_DIGEST);
        let list = binary::block_list([&record, &PrebuiltBlocks::new()]);
        if std::env::var_os("ORCHARD_CIRCUIT_TEST_GENERATE_NEW_PROOF").is_some() {
            let path = "src/circuit_data/binary_blocks_ironwood_key_switch_validity";
            fs::write(path, &list).expect("write the list of blocks");
        } else {
            assert!(
                list == BLOCKS,
                "the binary circuit builds other blocks than the list names, or in another \
                 order: write it anew"
            );
        }
        // Built ahead, each is copied, and none is left to build.
        let ahead = PrebuiltBlocks::recording();
        let key = KeySwitchValidityKey::compile_ahead(&ahead, &list).unwrap();
        assert_eq!(key.key.key_digest(), KEY_DIGEST);
        assert_eq!(ahead.unused(), 0);
        assert!(ahead.built().is_empty());
    }

    /// Set `ORCHARD_CIRCUIT_TEST_GENERATE_NEW_PROOF` to write a new digest.
    #[test]
    fn key_matches_the_pinned_digest() {
        let digest = KeySwitchValidityKey::compile().unwrap().key.key_digest();
        if std::env::var_os("ORCHARD_CIRCUIT_TEST_GENERATE_NEW_PROOF").is_some() {
            let path = "src/circuit_data/circuit_description_ironwood_key_switch_validity";
            fs::write(path, digest).expect("write the key digest");
            return;
        }
        assert_eq!(digest, KEY_DIGEST);
    }

    const PROOF_PATH: &str =
        "src/circuit_data/circuit_proof_test_case_ironwood_key_switch_validity.bin";
    /// The stored case of the key: its public columns and a proof of them.
    const CASE: &[u8] = include_bytes!(
        "../../../../circuit_data/circuit_proof_test_case_ironwood_key_switch_validity.bin"
    );

    /// The pinned key accepts its stored case. Setting
    /// `ORCHARD_CIRCUIT_TEST_GENERATE_NEW_PROOF` proves the case again and writes it.
    #[test]
    fn the_stored_proof_verifies() {
        let key = KeySwitchValidityKey::new().unwrap();
        let Some(case) = stored::Case::read(CASE) else {
            let mut wallet = Wallet::new();
            let witness: Witness = wallet.witness();
            let (extra, trapdoor) = opening(&wallet.sk, &witness);
            let commitment = KeyCommitment::derive(&wallet.fvk, &extra, &trapdoor);
            let proof = key.prove(&witness, &extra, &trapdoor, SIGHASH).unwrap();
            let instance = witness.instance(SIGHASH);
            assert!(key.verify_validity(&instance, &commitment, &proof));
            stored::Case::write(PROOF_PATH, &columns(&instance, &commitment), proof.as_ref());
            return;
        };
        let instances = instance_refs(&case.columns);
        assert!(key.accepts(&instances));
        let proof = HinokiProof::from_bytes(&key.key, &case.proof).expect("the proof decodes");
        assert_eq!(proof.to_bytes(), case.proof);
        assert!(key.key.verify(&instances, &proof));
        let mut changed = case.columns.clone();
        changed[SIGHASH_COLUMN][0] += Fp::ONE;
        assert!(!key.key.verify(&instance_refs(&changed), &proof));
    }

    /// The verifier's run on the stored case, as a Lean fixture, and the key file.
    /// `pq_shielded::fingerprint` says where they go.
    #[cfg(feature = "recovery-fingerprint")]
    #[test]
    fn recovery_fingerprint_key_switch_validity() {
        let key = KeySwitchValidityKey::new().unwrap();
        let exports = crate::pq_shielded::fingerprint::Exports {
            name: "KeySwitchValidity",
            stem: "key_switch_validity",
            pinned: KEY_DIGEST,
        };
        let Some(case) = stored::Case::read(CASE) else {
            return;
        };
        exports.accepted(&key.key, &case.columns, &case.proof);
        exports.key_file(&key.key);
    }

    #[test]
    fn a_proof_binds_every_public_input() {
        let mut wallet = Wallet::new();
        let witness: Witness = wallet.witness();
        let (extra, trapdoor) = opening(&wallet.sk, &witness);
        let commitment = KeyCommitment::derive(&wallet.fvk, &extra, &trapdoor);
        let key = KeySwitchValidityKey::new().unwrap();
        let proof = key.prove(&witness, &extra, &trapdoor, SIGHASH).unwrap();
        let instance = witness.instance(SIGHASH);
        assert!(key.verify_validity(&instance, &commitment, &proof));

        for word in 0..DIGEST_WORDS {
            let mut changed = commitment.to_bytes();
            changed[word * size_of::<u64>()] ^= 1;
            let changed = KeyCommitment::from_bytes(changed);
            assert!(
                !key.verify_validity(&instance, &changed, &proof),
                "C word {word}"
            );
        }
        let other: Witness = wallet.witness();
        let other = other.instance(SIGHASH);
        let mut changes = vec![witness.instance([0; SIGHASH_BYTES])];
        let mut change = |edit: &dyn Fn(&mut KeySwitchInstance)| {
            let mut changed = instance.clone();
            edit(&mut changed);
            changes.push(changed);
        };
        change(&|changed| changed.anchor.root[0] ^= 1);
        change(&|changed| changed.value_balance = ValueSum::zero());
        change(&|changed| changed.nullifiers.swap(0, KEY_SWITCH_INPUTS - 1));
        for index in 0..KEY_SWITCH_INPUTS {
            let nullifier = Nullifier::dummy(&mut wallet.rng);
            change(&|changed| changed.nullifiers[index] = nullifier);
        }
        for index in 0..KEY_SWITCH_OUTPUTS {
            change(&|changed| changed.commitments[index] = other.commitments[index]);
        }
        for (index, changed) in changes.iter().enumerate() {
            assert!(
                !key.verify_validity(changed, &commitment, &proof),
                "change {index}"
            );
        }
        let mut bytes = proof.as_ref().to_vec();
        bytes.pop();
        assert!(!key.verify_validity(&instance, &commitment, &Proof::new(bytes)));
    }

    #[test]
    fn rejects_a_valid_raw_proof_with_a_repeated_nullifier() {
        // The bare relation lets one note fill two inputs. Only the checks around it
        // refuse that, when proving and when verifying.
        let mut wallet = Wallet::new();
        let inputs = core::array::from_fn(|index| wallet.input(index.max(1)));
        let witness = wallet.spend(inputs, 1).unwrap();
        let (extra, trapdoor) = opening(&wallet.sk, &witness);
        let key = KeySwitchValidityKey::new().unwrap();
        assert!(key.prove(&witness, &extra, &trapdoor, SIGHASH).is_err());

        let honest = Honest::spending(&wallet, &witness);
        let columns = columns(&honest.instance, &honest.commitment);
        let instances = instance_refs(&columns);
        let paths = paths(&honest.circuit.inputs).unwrap();
        let inputs = key.recipe.witness_inputs(&paths, &honest.preimages, &[]);
        let raw = key
            .key
            .prove_circuit_with_binary(&honest.circuit, &instances, &inputs.unwrap())
            .unwrap();
        assert!(key.key.verify(&instances, &raw));
        let raw = Proof::new(raw.to_bytes());
        assert!(!key.verify_validity(&honest.instance, &honest.commitment, &raw));
    }

    /// A wallet with more notes than fit one JoinSplit, some of them of a one-time key, and
    /// one in the Orchard pool, switches them all with one authorization.
    #[test]
    fn one_authorization_covers_every_proof_of_its_transaction() {
        let mut wallet = Wallet::new().with_one_time_key(REFUND);
        let witnesses: [Witness; 2] =
            [0, KEY_SWITCH_INPUTS].map(|first| wallet.witness_from(first));
        let (extra, trapdoor) = opening(&wallet.sk, &witnesses[0]);
        let commitment = KeyCommitment::derive(&wallet.fvk, &extra, &trapdoor);
        let authorization_key = KeySwitchAuthKey::new().unwrap();
        let key = KeySwitchValidityKey::new().unwrap();
        let authorize = |sk: &SpendingKey, extra: &KeyCommitmentExtra, message: [u8; 32]| {
            authorization_key
                .prove(sk, extra, &trapdoor, &message)
                .unwrap()
        };
        let prove = |witness: &Witness, extra, trapdoor, sighash| {
            let validity = key.prove(witness, extra, trapdoor, sighash).unwrap();
            (witness.instance(sighash), validity)
        };
        let [first, second] =
            (witnesses.each_ref()).map(|witness| prove(witness, &extra, &trapdoor, SIGHASH));
        let orchard_key = KeySwitchOrchardKey::new().unwrap();
        let verify = |authorization: &KeySwitchAuthProof,
                      join_splits: &[&(_, _)],
                      recoveries: &[&(_, _)]| {
            let join_splits: Vec<_> = join_splits.iter().map(|(i, p)| (i, p)).collect();
            let recoveries: Vec<_> = recoveries.iter().map(|(i, p)| (i, p)).collect();
            key.verify(
                &authorization_key,
                &orchard_key,
                &commitment,
                authorization.as_bytes(),
                &join_splits,
                &recoveries,
            )
        };
        let accepts = |authorization: &_, join_splits: &[&(KeySwitchInstance, Proof)]| {
            verify(authorization, join_splits, &[])
        };
        let authorization = authorize(&wallet.sk, &extra, SIGHASH);
        assert!(accepts(&authorization, &[&first, &second]));

        // An authorization of another transaction, another commitment of this wallet or
        // another wallet doesn't authorize this one, and neither does a validity proof.
        let stranger = SpendingKey::from_bytes([7; 32]).unwrap();
        let blank = KeyCommitmentExtra::from_bytes([0; KEY_COMMITMENT_EXTRA_BYTES]);
        for refused in [
            authorize(&wallet.sk, &extra, [0; 32]),
            authorize(&wallet.sk, &blank, SIGHASH),
            authorize(&stranger, &extra, SIGHASH),
            KeySwitchAuthProof::from_bytes(first.1.as_ref().to_vec()),
        ] {
            assert!(!accepts(&refused, &[&first, &second]));
        }

        // It covers no JoinSplit of another transaction or under another commitment, not a
        // changed one, and not one that spends the same notes again.
        let elsewhere = prove(&witnesses[1], &extra, &trapdoor, [0; SIGHASH_BYTES]);
        let (own_extra, own_trapdoor) = opening(&wallet.sk, &witnesses[1]);
        let unlinked = prove(&witnesses[1], &own_extra, &own_trapdoor, SIGHASH);
        let mut changed = second.clone();
        changed.0.value_balance = ValueSum::zero();
        for refused in [&elsewhere, &unlinked, &changed, &first] {
            assert!(!accepts(&authorization, &[&first, refused]));
        }
        assert!(!accepts(&authorization, &[]));

        // The same holds for the spend of an Orchard note, which needs a JoinSplit beside it.
        let address = wallet.fvk.address_at(0u32, Scope::External);
        let nullifier = Nullifier::dummy(&mut wallet.rng);
        let value = NoteValue::from_raw(5);
        let (action, _) = fake_compact_action(&mut wallet.rng, nullifier, address, value, None);
        let tree = OrchardRecoveryTree::build([&action]).unwrap();
        let paths = [tree.path(0).unwrap()];
        let mut recover = |extra, trapdoor, sighash| {
            let fvk = wallet.fvk.clone();
            let witness =
                KeySwitchOrchardWitness::new(fvk, tree.anchor(), &paths, &mut wallet.rng).unwrap();
            let proof = orchard_key.prove(&witness, extra, trapdoor, sighash);
            let instance = KeySwitchOrchardInstance::from_parts(
                tree.anchor(),
                witness.nullifiers(),
                sighash,
                witness.value_balance(),
            );
            (instance, proof.unwrap())
        };
        let recovery = recover(&extra, &trapdoor, SIGHASH);
        let again = recover(&extra, &trapdoor, SIGHASH);
        let elsewhere = recover(&extra, &trapdoor, [0; SIGHASH_BYTES]);
        let unlinked = recover(&own_extra, &own_trapdoor, SIGHASH);
        assert!(verify(&authorization, &[&first, &second], &[&recovery]));
        assert!(verify(&authorization, &[&first], &[&again]));
        for refused in [&[&recovery, &again][..], &[&elsewhere], &[&unlinked]] {
            assert!(!verify(&authorization, &[&first], refused));
        }
        assert!(!verify(&authorization, &[], &[&recovery]));
        let foreign = authorize(&stranger, &extra, SIGHASH);
        assert!(!verify(&foreign, &[&first], &[&recovery]));
    }

    mod combined;

    /// The circuit and hash inputs of a key switch, and its public inputs.
    struct Honest {
        circuit: KeySwitchValidity,
        preimages: Vec<Vec<u8>>,
        instance: KeySwitchInstance,
        commitment: KeyCommitment,
    }

    impl Honest {
        fn new() -> Self {
            let mut wallet = Wallet::new();
            let witness = wallet.witness();
            Self::spending(&wallet, &witness)
        }

        fn spending(wallet: &Wallet, witness: &Witness) -> Self {
            let (extra, trapdoor) = opening(&wallet.sk, witness);
            let preimage = commitment_preimage(&wallet.fvk, &extra, &trapdoor);
            Self {
                circuit: KeySwitchValidity::new(
                    &wallet.fvk,
                    &extra,
                    &trapdoor,
                    witness.one_time_key(),
                    witness.notes(),
                ),
                preimages: preimages::capture_validity(witness, preimage).unwrap(),
                instance: witness.instance(SIGHASH),
                commitment: KeyCommitment::derive(&wallet.fvk, &extra, &trapdoor),
            }
        }

        fn mock(&self) -> MockProver<Fp> {
            let columns = columns(&self.instance, &self.commitment);
            MockProver::run(ROW_LOG, &self.circuit, columns).unwrap()
        }
    }

    #[test]
    fn rejects_keys_that_do_not_open_the_commitment() {
        let honest = Honest::new();
        honest.mock().assert_satisfied();

        // The commitment to `fvk` with the `extra` and trapdoor that `changed` witnesses.
        let commit = |changed: &Honest, fvk: &FullViewingKey| {
            let mut preimage = changed.preimages.last().unwrap().clone();
            preimage[AK_BYTE..][..3 * 32].copy_from_slice(&fvk.to_bytes());
            hash(&preimage)
        };

        // Another wallet's commitment, another `extra` and another trapdoor.
        let mut changed = Honest::new();
        let other = FullViewingKey::from(&SpendingKey::from_bytes([7; 32]).unwrap());
        changed.commitment = commit(&changed, &other);
        assert!(changed.mock().verify().is_err());
        let mut changed = Honest::new();
        changed.circuit.extra = Value::known([0; KEY_COMMITMENT_EXTRA_BYTES]);
        assert!(changed.mock().verify().is_err());
        let mut changed = Honest::new();
        changed.circuit.trapdoor = Value::known([0; 32]);
        assert!(changed.mock().verify().is_err());

        // A commitment that does open to other keys, which don't own the inputs.
        let mut changed = Honest::new();
        let keys = other.to_bytes();
        let (keys, _) = keys.as_chunks::<32>();
        changed.circuit.keys = Value::known([keys[0], keys[1], keys[2]]);
        changed.commitment = commit(&changed, &other);
        assert!(changed.mock().verify().is_err());
    }

    /// A changed nullifier, output commitment, balance or word of `C` breaks the copy that
    /// ties it to the circuit.
    #[test]
    fn rejects_each_changed_public_value() {
        let honest = Honest::new();
        let mut columns = columns(&honest.instance, &honest.commitment);
        let mut changed = Vec::new();
        for (column, values) in columns.iter_mut().enumerate() {
            // The transcript binds `SigHash`, and gates bind the anchor to each root.
            let first = match column {
                PRIMARY_COLUMN => NULLIFIER_ROW,
                SIGHASH_COLUMN => continue,
                _ => 0,
            };
            for (row, value) in values.iter_mut().enumerate().skip(first) {
                *value += Fp::ONE;
                changed.push((column, row));
            }
        }
        let notes = KEY_SWITCH_INPUTS + KEY_SWITCH_OUTPUTS;
        assert_eq!(changed.len(), notes + 1 + DIGEST_WORDS);
        let failures = MockProver::run(ROW_LOG, &honest.circuit, columns)
            .unwrap()
            .verify()
            .unwrap_err();
        for (column, row) in changed {
            let copy = VerifyFailure::Permutation {
                column: (Any::Instance, column).into(),
                location: FailureLocation::OutsideRegion { row },
            };
            assert!(failures.contains(&copy), "column {column}, row {row}");
        }
    }

    #[test]
    fn rejects_a_noncanonical_rivk() {
        // `rivk_ext + r_P` fits in 32 bytes and gives the same external incoming viewing
        // key. In a spend of external notes only the range check of `rivk_ext` can then
        // reject a commitment to those bytes.
        let mut wallet = Wallet::new();
        let (witness, _) = external_spend(&mut wallet);
        let mut changed = Honest::spending(&wallet, &witness);
        changed.mock().assert_satisfied();
        let preimage = changed.preimages.last_mut().unwrap();
        let (keys, _) = preimage[AK_BYTE..].as_chunks_mut::<32>();
        let mut carry = 1u16;
        for (byte, add) in keys[2].iter_mut().zip((-Scalar::ONE).to_repr()) {
            carry += u16::from(*byte) + u16::from(add);
            *byte = carry as u8;
            carry >>= 8;
        }
        assert_eq!(carry, 0);
        changed.circuit.keys = Value::known([keys[0], keys[1], keys[2]]);
        changed.commitment = hash(preimage);
        assert!(changed.mock().verify().is_err());
    }

    /// The commitment whose hash input is `preimage`.
    fn hash(preimage: &[u8]) -> KeyCommitment {
        KeyCommitment::from_bytes(
            *blake2b_simd::Params::new()
                .personal(PRF_EXPAND_PERSONALIZATION)
                .hash(preimage)
                .as_array(),
        )
    }

    #[test]
    fn rejects_a_noncanonical_ak() {
        // Setting the top bit of `ak` changes what `C` commits to, but not the external
        // incoming viewing key, which hashes the other 255 bits. In a spend of external
        // notes only the range check of `ak` can then reject it.
        let mut wallet = Wallet::new();
        let (witness, _) = external_spend(&mut wallet);
        let mut changed = Honest::spending(&wallet, &witness);
        changed.mock().assert_satisfied();

        let preimage = changed.preimages.last_mut().unwrap();
        let (keys, _) = preimage[AK_BYTE..].as_chunks_mut::<32>();
        keys[0][31] |= 0x80;
        changed.circuit.keys = Value::known([keys[0], keys[1], keys[2]]);
        changed.commitment = hash(preimage);
        assert!(changed.mock().verify().is_err());
    }

    #[test]
    fn rejects_a_noncanonical_nk() {
        // Setting the top bit of `nk` changes what `C` commits to, but not the external
        // incoming viewing key, which hashes the other 255 bits. The circuit then derives
        // each nullifier from `nk + 2^255` as a field element, which gives every note a
        // second nullifier. With those nullifiers in public, and outputs that take them
        // as `rho`, only the range check of `nk` can reject a spend of external notes.
        let mut wallet = Wallet::new();
        let (witness, spent) = external_spend(&mut wallet);
        let mut changed = Honest::spending(&wallet, &witness);
        changed.mock().assert_satisfied();

        let preimage = changed.preimages.last_mut().unwrap();
        let (keys, _) = preimage[AK_BYTE..].as_chunks_mut::<32>();
        // The viewing key whose `nk` is the element that the circuit then reads.
        let mut wrapped = wallet.fvk.to_bytes();
        let nk = Fp::from_repr(keys[1]).unwrap() + Fp::from(2).pow([255]);
        wrapped[32..64].copy_from_slice(&nk.to_repr());
        let wrapped = FullViewingKey::from_bytes(&wrapped).unwrap();
        keys[1][31] |= 0x80;
        changed.circuit.keys = Value::known([keys[0], keys[1], keys[2]]);
        changed.commitment = hash(preimage);

        let nullifiers = spent.map(|note| note.nullifier(&wrapped));
        let outputs: [Note; KEY_SWITCH_OUTPUTS] = core::array::from_fn(|index| {
            let output = &witness.output_notes()[index];
            let rho = Rho::from_nf_old(nullifiers[index]);
            let (recipient, value) = (output.recipient(), output.value());
            Note::new(recipient, value, rho, NoteVersion::V3, &mut wallet.rng)
        });
        changed.circuit.outputs = outputs.each_ref().map(OutputNote::known);
        changed.instance.nullifiers = nullifiers;
        changed.instance.commitments = outputs.each_ref().map(|note| note.commitment().into());
        assert!(changed.mock().verify().is_err());
    }

    #[cfg(feature = "test-rigidity")]
    #[test]
    fn rejects_a_commitment_that_the_binary_trace_does_not_compute() {
        let honest = Honest::new();
        let key = KeySwitchValidityKey::new().unwrap();
        // The commitment is the last delegated hash. Tell the circuit another first word
        // for its digest, and claim that word in public.
        let (_, sites) = rigidity::sites(|| honest.mock());
        let word = sites
            .iter()
            .enumerate()
            .filter(|(_, name)| name.as_str() == "binary BLAKE2b digest word")
            .map(|(index, _)| index)
            .rev()
            .nth(DIGEST_WORDS - 1)
            .unwrap();
        let (_, lie) = rigidity::lie(word, || honest.mock());
        let Some(Lie::Cell {
            honest: was, told, ..
        }) = lie
        else {
            panic!("expected a cell lie");
        };
        let mut columns = columns(&honest.instance, &honest.commitment);
        let first = columns.last_mut().unwrap().first_mut().unwrap();
        assert_eq!(*first, was);
        *first = told;

        let (prover, _) = rigidity::lie(word, || {
            MockProver::run(ROW_LOG, &honest.circuit, columns.clone()).unwrap()
        });
        prover.assert_satisfied();
        assert!(key.accepts(&instance_refs(&columns)));
        let (rejected, _) = rigidity::lie(word, || {
            !key.prove_circuit(&honest.circuit, &honest.preimages, &columns)
                .is_ok_and(|proof| key.key.verify(&instance_refs(&columns), &proof))
        });
        assert!(rejected);

        // Each part of the hash input that the trace takes must be what the circuit
        // captured: the trapdoor, `ak`, `nk`, `rivk_ext` and `extra`.
        let columns = super::columns(&honest.instance, &honest.commitment);
        for byte in [0, AK_BYTE, AK_BYTE + 32, AK_BYTE + 64, AK_BYTE + 96] {
            let mut preimages = honest.preimages.clone();
            preimages.last_mut().unwrap()[byte] ^= 1;
            assert!(
                !key.prove_circuit(&honest.circuit, &preimages, &columns)
                    .is_ok_and(|proof| key.key.verify(&instance_refs(&columns), &proof)),
                "byte {byte}"
            );
        }
    }
}
