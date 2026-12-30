//! The compiled payment statement and its proofs.

use alloc::{string::String, vec::Vec};
use core::{fmt, ops::Range};

use crate::backend::halo2_proofs::plonk::{Circuit, ConstraintSystem};
#[cfg(any(test, not(feature = "multicore")))]
use hinoki::BinaryCircuitBuilder;
#[cfg(feature = "multicore")]
use hinoki::PrebuiltBlocks;
use hinoki::{HinokiKey, HinokiProof, HinokiVerifier, InstanceShape, InstanceValue, KeygenOptions};

#[cfg(feature = "multicore")]
use super::super::super::ahead::{Ahead, Early, part_builder};

use super::{
    super::{
        Fp, Instance, JoinSplitWitness, SIGHASH_BYTES, bonsai_payment::BonsaiPayment, row_log,
    },
    BALANCE_ROW, PRF_WORD_BUDGET, ROOT_LIMBS, SIGHASH_COLUMN, WIDE_FOLD_PROFILE, binary,
    distinct_nullifiers, instance_refs,
    layout::Layout,
    paths, preimages, primary_len, shape_columns, signature,
};
use crate::{
    Proof,
    hardware_wallet::{
        KEY_BYTES, PUBLIC_KEY_BYTES, SIGNATURE_BYTES, bonsai_qk, bonsai_viewing_key,
    },
    keys::{FullViewingKey, SpendingKey},
};

/// Separates this statement's transcripts from the other JoinSplit statements'. Not
/// assigned yet.
const TRANSCRIPT_DOMAIN: &[u8] = b"zcash/ironwood-bonsai-payment/native-pallas/v1";

/// Pins what [`super::pinned_digest`] pins, for a payment of `notes` inputs and outputs.
const fn pinned_digest(notes: usize) -> &'static [u8] {
    match notes {
        2 => include_bytes!("../../../../../circuit_data/circuit_description_ironwood_payment"),
        5 => include_bytes!("../../../../../circuit_data/circuit_description_ironwood_payment_5"),
        _ => panic!("a payment has 2 or 5 inputs and outputs"),
    }
}

/// The blocks of a payment's membership paths and signature check that are
/// built once and copied: the list that [`binary::announce`] takes. A test
/// keeps it the list of the blocks that the circuit builds, in the order
/// that [`binary::block_list`] gives them.
///
/// A key's build is as long as the longest chain of work in it, which on
/// some machines is the signature check: one thread that builds each kind
/// of block and then copies it. With the list the kinds are built beside
/// it from the start, and the check copies them all.
#[cfg(feature = "multicore")]
const BLOCKS: &[u8] = include_bytes!("../../../../../circuit_data/binary_blocks_ironwood_payment");

/// [`BLOCKS`] for a payment that groups note hashes. The compressions of
/// those hashes have gates where the others have word additions, and the
/// hashes after them take the additions in another order, so its kinds of
/// block are not those of a payment that groups none.
#[cfg(feature = "multicore")]
const GROUPED_BLOCKS: &[u8] =
    include_bytes!("../../../../../circuit_data/binary_blocks_ironwood_payment_grouped");

/// Circuit domain size for a payment of `notes` inputs and outputs. All its BLAKE2b is in
/// the binary circuit, so 2 notes fit in fewer rows than [`row_log`] leaves for a layout
/// that checks BLAKE2b in its gates.
const fn payment_row_log(notes: usize) -> u32 {
    match notes {
        2 => 13,
        _ => row_log(notes, notes),
    }
}

/// How many of the last PRFexpand calls of a payment of `notes` inputs and outputs the
/// binary circuit builds first, so that they share projections
/// ([`binary::compile`]).
///
/// Blocks share a projection in groups of at least eight. Each note has one `psi` call
/// and one `rcm` call, and the calls of one kind have the same blocks. So 5 notes take
/// the calls of the last 4 inputs and of their outputs, which are 8 of each kind. The
/// calls before them check their additions as words, which a group cannot hold. With
/// 2 notes there are 4 calls of each kind, too few for a group.
const fn grouped_hashes(notes: usize) -> usize {
    match notes {
        5 => 16,
        _ => 0,
    }
}

/// The public inputs of a payment: those of its JoinSplit, and the position of its first
/// input below `SigHash`.
fn public_inputs<const N: usize>(instance: &Instance<N>, first_input: u16) -> Vec<Vec<Fp>> {
    let mut columns = instance.to_halo2_instance();
    columns[SIGHASH_COLUMN].push(Fp::from(u64::from(first_input)));
    columns
}

/// The shape of [`public_inputs`] for `notes` inputs and outputs.
fn public_shape(notes: usize) -> InstanceShape {
    let fields = primary_len(notes, notes) - ROOT_LIMBS;
    let mut columns = shape_columns(1, fields, 0, BALANCE_ROW + 1);
    columns[SIGHASH_COLUMN].push(InstanceValue::Unsigned(u16::BITS as u8));
    InstanceShape::new(columns)
}

/// What authorizes a payment without its spending key: a Bonsai signature, the inputs it
/// covers, and the key that made it. Keep them private, since any of them can link the
/// wallet's payments.
#[derive(Clone)]
pub struct BonsaiAuthorization {
    /// The Bonsai public key that the addresses of the spent notes commit to.
    pub public_key: [u8; PUBLIC_KEY_BYTES],
    /// The positions of the inputs that the signature authorizes, among the inputs of all
    /// the transaction's Ironwood JoinSplits in order.
    pub inputs: Range<u16>,
    /// The signature of that key over the
    /// [`payment_message`](crate::hardware_wallet::payment_message) of the transaction's
    /// `SigHash` and `inputs`, under the profile and context of
    /// [`BONSAI_V2`](crate::hardware_wallet::BONSAI_V2). One signature authorizes every
    /// JoinSplit whose inputs are all in the range.
    pub signature: [u8; SIGNATURE_BYTES],
}

/// Fills the signature check of a payment that a spending key authorizes. The check fails,
/// which the circuit allows there.
const NO_SIGNATURE: BonsaiAuthorization = BonsaiAuthorization {
    public_key: [0; PUBLIC_KEY_BYTES],
    inputs: 0..0,
    signature: [0; SIGNATURE_BYTES],
};

/// Fills the derivation from `sk` of a payment that a signature authorizes. Its keys may
/// differ from the payment's, but its `ask` has to be nonzero, and is.
const NO_SPENDING_KEY: [u8; KEY_BYTES] = [0; KEY_BYTES];

impl fmt::Debug for BonsaiAuthorization {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // Deliberately redacted: the fields link the wallet's payments.
        f.debug_struct("BonsaiAuthorization")
            .finish_non_exhaustive()
    }
}

/// The compiled payment statement with `N` inputs and `N` outputs, shared by provers and
/// verifiers. `N` is 2 or 5. Another size fails to compile.
///
/// It proves an IronwoodJoinSplit whose prover knows the spending key of its inputs, or
/// whose inputs are at addresses that commit to a Bonsai key that signed the transaction and
/// the positions of these inputs in it. It shows neither which of the two holds, nor the keys
/// or the signature.
///
/// Experimental: the hash that ties an address to the key and the transcript domain are
/// placeholders until assigned, and Hinoki's complete soundness and zero-knowledge
/// analyses are still open.
pub struct BonsaiJoinSplitKey<const N: usize> {
    key: HinokiKey,
    recipe: binary::Recipe,
}

impl<const N: usize> fmt::Debug for BonsaiJoinSplitKey<N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("BonsaiJoinSplitKey").finish_non_exhaustive()
    }
}

impl<const N: usize> BonsaiJoinSplitKey<N> {
    /// Compiles the statement and checks it against the pinned key digest of its size,
    /// so a prover and a verifier agree on the relation and its opening profile.
    pub fn new() -> Result<Self, String> {
        let key = Self::compile()?;
        if key.key.key_digest() != pinned_digest(N) {
            return Err("compiled payment key differs from the pinned digest".into());
        }
        Ok(key)
    }

    /// Compiles the statement without checking the pinned digest.
    fn compile() -> Result<Self, String> {
        Self::compile_grouping(const { grouped_hashes(N) })
    }

    /// Compiles the statement with the last `grouped` hashes built first.
    fn compile_grouping(grouped: usize) -> Result<Self, String> {
        // The signature check is the last part of the binary circuit and
        // most of it, and it reads nothing of the parts before it. Build it
        // on another worker from the start, for the binary circuit to
        // append when it gets there.
        #[cfg(feature = "multicore")]
        {
            let list = if grouped == 0 { BLOCKS } else { GROUPED_BLOCKS };
            let blocks = PrebuiltBlocks::new();
            Self::compile_ahead_grouping([&blocks, &blocks], list, grouped)
        }
        #[cfg(not(feature = "multicore"))]
        Self::compile_with(
            || binary::paths::<N>(BinaryCircuitBuilder::new().with_constant_folding()),
            || None,
            grouped,
        )
    }

    /// [`Self::compile`], with the blocks of `list` built ahead in the first
    /// of `blocks`. The membership paths and the hashes copy the first, and
    /// the signature check the second, which a build gives the same blocks.
    /// A test gives each a record of its own, to see what each builds.
    #[cfg(feature = "multicore")]
    fn compile_ahead(blocks: [&PrebuiltBlocks; 2], list: &[u8]) -> Result<Self, String> {
        Self::compile_ahead_grouping(blocks, list, const { grouped_hashes(N) })
    }

    /// [`Self::compile_ahead`], with the last `grouped` hashes built first.
    #[cfg(feature = "multicore")]
    fn compile_ahead_grouping(
        [blocks, check]: [&PrebuiltBlocks; 2],
        list: &[u8],
        grouped: usize,
    ) -> Result<Self, String> {
        // The kinds of block that the binary circuit copies are built on
        // threads of their own, from now. The circuit waits for one that
        // it comes to first.
        //
        // Reading the list takes a few milliseconds, which the first block
        // and the field circuit need not wait for. So a thread reads it,
        // and each block is built from when it is read. A part of the
        // binary circuit starts when the whole list is read: a block that
        // it came to before would not be one that it waits for.
        let ahead = Ahead::default();
        // A circuit that groups hashes spends fewer word additions on
        // them, and has some left when it comes to the signature check.
        let signature = Early::new(|| {
            ahead.wait();
            binary::signature(part_builder(check), grouped != 0, N as u16)
        });
        // The membership paths are the first part of the binary circuit, and
        // their gates do not depend on where the field circuit puts its
        // cells. Another worker builds them from the start. Only the binary
        // circuit waits for them: they can take longer than the field
        // circuit takes to be synthesized, and its field side goes on then.
        let paths = Early::new(|| {
            ahead.wait();
            binary::paths::<N>(part_builder(blocks))
        });
        // A thread of its own starts at once. The pool takes up a
        // task when one of its workers next looks for work, which for
        // this one was a tenth of a second into the build.
        std::thread::scope(|scope| {
            // The synthesis is what the field side of the key waits for,
            // and it multiplies a few generators, each of which takes
            // about a millisecond to get ready the first time. With
            // another processor that is done beside it.
            if maybe_rayon::current_num_threads() > 1 {
                scope.spawn(super::super::prepare_fixed_bases);
            }
            ahead.build_on(scope, |announced| binary::announce(blocks, list, announced));
            scope.spawn(|| signature.run());
            let key = || Self::compile_with(|| paths.take(), || signature.take().ok(), grouped);
            maybe_rayon::join(key, || paths.run()).0
        })
    }

    /// [`Self::compile`], asking `paths` for the membership paths when the
    /// binary circuit is built, and `signature` for the signature check
    /// when the binary circuit has come to it.
    fn compile_with(
        paths: impl FnOnce() -> Result<binary::Paths, &'static str> + Send,
        signature: impl FnOnce() -> Option<binary::Signature> + Send,
        grouped: usize,
    ) -> Result<Self, String> {
        let circuit = BonsaiPayment::<N>::unknown();
        // Configured once, for finding the cells and for the key.
        let mut cs = ConstraintSystem::default();
        let config = BonsaiPayment::<N>::configure(&mut cs);
        let lengths = preimages::payment_lengths(N);
        let k = const { payment_row_log(N) };
        // Inlining fits a payment of 2 notes in a commitment of half the size.
        let configured = (cs, config.clone());
        let layout =
            Layout::<N>::discover_configured(k, &circuit, configured, &config, Some(&lengths))?;
        let signature_cells = (layout.signature.as_slice())
            .try_into()
            .map_err(|_| "expected every cell of the signature check")?;
        // Compile the field circuit for these bindings while the binary
        // circuit is built.
        let bindings = binary::bindings(
            &layout.leaves,
            &layout.roots,
            &layout.hashes,
            Some(signature_cells),
        );
        let mut recipe = None;
        let key = KeygenOptions::default().compile_synthesized(
            layout.synthesized,
            TRANSCRIPT_DOMAIN,
            public_shape(N),
            &bindings,
            || {
                let (binary, made) = binary::compile_after(
                    paths()?,
                    signature,
                    layout.leaves,
                    layout.roots,
                    &layout.hashes,
                    grouped,
                    PRF_WORD_BUDGET,
                    Some(signature_cells),
                )?;
                recipe = Some(made);
                Ok(binary)
            },
            WIDE_FOLD_PROFILE,
        )?;
        let recipe = recipe.expect("the key has the binary circuit of this recipe");
        Ok(Self { key, recipe })
    }

    /// Proves the JoinSplit of `witness` in a transaction with digest `sighash`, where its
    /// first input has position `first_input`: the number of inputs of the transaction's
    /// Ironwood JoinSplits before this one.
    ///
    /// Fails if the viewing key of `witness` doesn't commit to the key of `authorization`,
    /// or if the signature isn't over `sighash` and a range with all its inputs.
    pub fn prove(
        &self,
        authorization: &BonsaiAuthorization,
        witness: &JoinSplitWitness<N>,
        sighash: [u8; SIGHASH_BYTES],
        first_input: u16,
    ) -> Result<Proof, String> {
        let fvk = witness.viewing_key();
        if bonsai_viewing_key(fvk, &authorization.public_key).as_ref() != Some(fvk) {
            return Err("the inputs' addresses do not commit to the signing key".into());
        }
        self.prove_authorized(None, authorization, witness, sighash, first_input)
    }

    /// [`Self::prove`] for inputs at the addresses that the spending key `sk` derives, which
    /// need no signature. The proof doesn't show which of the two authorized it.
    ///
    /// Fails if the viewing key of `witness` isn't that of `sk`.
    pub fn prove_with_spending_key(
        &self,
        sk: &SpendingKey,
        witness: &JoinSplitWitness<N>,
        sighash: [u8; SIGHASH_BYTES],
        first_input: u16,
    ) -> Result<Proof, String> {
        if FullViewingKey::from(sk) != *witness.viewing_key() {
            return Err("the inputs' addresses do not derive from the spending key".into());
        }
        self.prove_authorized(Some(sk), &NO_SIGNATURE, witness, sighash, first_input)
    }

    /// Proves a payment that `sk` authorizes if it is given, and `authorization` otherwise.
    fn prove_authorized(
        &self,
        sk: Option<&SpendingKey>,
        authorization: &BonsaiAuthorization,
        witness: &JoinSplitWitness<N>,
        sighash: [u8; SIGHASH_BYTES],
        first_input: u16,
    ) -> Result<Proof, String> {
        let by_sk = sk.is_some();
        let sk = sk.map_or(NO_SPENDING_KEY, |sk| *sk.to_bytes());
        let qk = bonsai_qk(&authorization.public_key);
        self.prove_circuit(
            &BonsaiPayment::new(witness.viewing_key(), by_sk, sk, qk, witness.notes()),
            &preimages::capture_payment(witness, &sk, &qk)?,
            &signature::witness(authorization, by_sk, &sighash, first_input),
            &public_inputs(&witness.instance(sighash), first_input),
        )
        .map(|proof| Proof::new(proof.to_bytes()))
    }

    /// Proves as [`Self::prove`] does, retrying up to `max_attempts` times when
    /// an attempt ends in a retryable [`hinoki::PublicAbort`].
    pub fn prove_with_retries(
        &self,
        authorization: &BonsaiAuthorization,
        witness: &JoinSplitWitness<N>,
        sighash: [u8; SIGHASH_BYTES],
        first_input: u16,
        max_attempts: usize,
    ) -> Result<Proof, super::super::super::retry::ProveRetryError> {
        let fvk = witness.viewing_key();
        if bonsai_viewing_key(fvk, &authorization.public_key).as_ref() != Some(fvk) {
            return Err(super::super::super::retry::ProveRetryError::Failed(
                "the inputs' addresses do not commit to the signing key".into(),
            ));
        }
        let qk = bonsai_qk(&authorization.public_key);
        let circuit = BonsaiPayment::new(fvk, false, NO_SPENDING_KEY, qk, witness.notes());
        let preimages = preimages::capture_payment(witness, &NO_SPENDING_KEY, &qk)
            .map_err(|err| super::super::super::retry::ProveRetryError::Failed(err.into()))?;
        let signature = signature::witness(authorization, false, &sighash, first_input);
        let columns = public_inputs(&witness.instance(sighash), first_input);
        super::super::super::retry::prove_with_retries(max_attempts, || {
            self.prove_circuit_checked(&circuit, &preimages, &signature, &columns)
                .map(|proof| Proof::new(proof.to_bytes()))
        })
    }

    /// Proves with `preimages` as the binary trace's BLAKE2b inputs and `signature` as those
    /// of its signature check.
    fn prove_circuit(
        &self,
        circuit: &BonsaiPayment<N>,
        preimages: &[Vec<u8>],
        signature: &[bool],
        columns: &[Vec<Fp>],
    ) -> Result<HinokiProof, String> {
        self.prove_circuit_checked(circuit, preimages, signature, columns)
            .map_err(String::from)
    }

    /// Proves with `preimages` and `signature`, preserving retryable public aborts.
    fn prove_circuit_checked(
        &self,
        circuit: &BonsaiPayment<N>,
        preimages: &[Vec<u8>],
        signature: &[bool],
        columns: &[Vec<Fp>],
    ) -> Result<HinokiProof, hinoki::ProveError> {
        let instances = instance_refs(columns);
        if !self.accepts(&instances) {
            return Err(hinoki::ProveError::Failed(
                "invalid payment public inputs".into(),
            ));
        }
        let paths = paths(&circuit.inputs).map_err(hinoki::ProveError::Failed)?;
        let inputs = self
            .recipe
            .witness_inputs(&paths, preimages, signature)
            .map_err(|err| hinoki::ProveError::Failed(err.into()))?;
        self.key
            .prove_circuit_with_binary(circuit, &instances, &inputs)
    }

    /// Keeps only what verifying needs, which takes less memory and verifies faster than
    /// the full key.
    pub fn into_verifier(self) -> BonsaiJoinSplitVerifier<N> {
        BonsaiJoinSplitVerifier(self.key.into_verifier())
    }

    /// Returns whether `proof` proves `instance` at `first_input`, like
    /// [`BonsaiJoinSplitVerifier::verify`] but slower. A wallet can check its own proof with
    /// it.
    pub fn verify(&self, instance: &Instance<N>, first_input: u16, proof: &Proof) -> bool {
        let columns = public_inputs(instance, first_input);
        let instances = instance_refs(&columns);
        self.accepts(&instances)
            && HinokiProof::from_bytes(&self.key, proof.as_ref())
                .is_some_and(|proof| self.key.verify(&instances, &proof))
    }

    fn accepts(&self, instances: &[&[Fp]]) -> bool {
        distinct_nullifiers::<N>(instances) && self.key.accepts_instance(instances)
    }
}

/// The part of a [`BonsaiJoinSplitKey`] that verifies proofs, for a transaction validator.
#[derive(Debug)]
pub struct BonsaiJoinSplitVerifier<const N: usize>(HinokiVerifier);

impl<const N: usize> BonsaiJoinSplitVerifier<N> {
    /// Returns whether `proof` proves `instance` with its first input at position
    /// `first_input`, as in [`BonsaiJoinSplitKey::prove`]. It rejects an instance that
    /// repeats a nullifier.
    ///
    /// The caller must check that the anchor is a root of the tree, that `sighash` is the
    /// digest of the transaction, that `first_input` is the position of this JoinSplit's
    /// first input in it, that the transaction's value balances add up, and that no
    /// nullifier repeats across the transaction or the chain.
    pub fn verify(&self, instance: &Instance<N>, first_input: u16, proof: &Proof) -> bool {
        let columns = public_inputs(instance, first_input);
        let instances = instance_refs(&columns);
        distinct_nullifiers::<N>(&instances)
            && self.0.accepts_instance(&instances)
            && self
                .0
                .decode_proof(proof.as_ref())
                .is_some_and(|proof| self.0.verify(&instances, &proof))
    }
}

#[cfg(all(test, feature = "test-rigidity"))]
mod statement_tests;

#[cfg(test)]
mod tests {
    use std::{fs, sync::OnceLock};

    use rand::{SeedableRng, rngs::StdRng};

    use super::{
        super::super::{SIGHASH_WORD_BYTES, SIGHASH_WORDS, Scalar, keygen_test_guard},
        *,
    };
    #[cfg(feature = "test-rigidity")]
    use crate::backend::halo2_gadgets::utilities::hinoki::rigidity;
    use crate::{
        backend::{
            ff::PrimeField,
            halo2_proofs::{circuit::Value, dev::MockProver},
        },
        hardware_wallet::QK_RIVK_DOMAIN,
        note::{Nullifier, PRF_EXPAND_PERSONALIZATION},
        pq_shielded::ironwood_joinsplit::tests::wallet::{SIGHASH, Wallet, bonsai_authorization},
        spec::to_scalar,
        value::ValueSum,
    };

    // A key prepares the generators that its circuit multiplies beside the
    // synthesis. One that it left out would be worked out by the synthesis,
    // which a key waits for.
    #[cfg(feature = "multicore")]
    #[test]
    fn a_payment_multiplies_only_the_generators_that_a_key_prepares() {
        use crate::backend::halo2_gadgets::ecc::chip::CompleteCurveConfig;
        fn check<const N: usize>() {
            let circuit = BonsaiPayment::<N>::unknown();
            let config = BonsaiPayment::<N>::configure(&mut ConstraintSystem::default());
            let lengths = preimages::payment_lengths(N);
            let k = const { payment_row_log(N) };
            // The synthesis runs on this thread, so what it works out is
            // counted here, whatever other tests do meanwhile.
            let prepared = CompleteCurveConfig::multiplications_prepared_here();
            Layout::<N>::discover(k, &circuit, &config, Some(&lengths)).unwrap();
            assert_eq!(
                CompleteCurveConfig::multiplications_prepared_here(),
                prepared
            );
        }
        super::super::super::prepare_fixed_bases();
        check::<2>();
        check::<5>();
    }

    // `compile` compiles the field circuit early for these bindings. If the
    // binary circuit bound others, that work would be done twice.
    #[test]
    fn the_binary_circuit_binds_the_cells_named_in_advance() {
        let _guard = keygen_test_guard();
        fn check<const N: usize>() {
            let circuit = BonsaiPayment::<N>::unknown();
            let config = BonsaiPayment::<N>::configure(&mut ConstraintSystem::default());
            let lengths = preimages::payment_lengths(N);
            let k = const { payment_row_log(N) };
            let layout = Layout::<N>::discover(k, &circuit, &config, Some(&lengths)).unwrap();
            let signature_cells = layout.signature.as_slice().try_into().unwrap();
            let (leaves, roots, hashes) = (layout.leaves, layout.roots, &layout.hashes);
            let mut expected = binary::bindings(&leaves, &roots, hashes, Some(signature_cells));
            let builder = BinaryCircuitBuilder::new().with_constant_folding();
            let (compiled, _) = binary::compile(
                builder,
                leaves,
                roots,
                hashes,
                grouped_hashes(N),
                PRF_WORD_BUDGET,
                Some(signature_cells),
            )
            .unwrap();
            let mut bound: Vec<_> = compiled.bindings().collect();
            expected.sort_unstable();
            bound.sort_unstable();
            assert_eq!(bound, expected);
        }
        check::<2>();
        // With 5 notes the circuit builds 16 of the hashes first, in groups.
        check::<5>();
    }

    /// The binary circuit of a payment of `N` notes that builds its last `grouped`
    /// hashes first.
    fn binary_circuit<const N: usize>(grouped: usize) -> hinoki::BinaryCircuit {
        let circuit = BonsaiPayment::<N>::unknown();
        let config = BonsaiPayment::<N>::configure(&mut ConstraintSystem::default());
        let lengths = preimages::payment_lengths(N);
        let k = const { payment_row_log(N) };
        let layout = Layout::<N>::discover(k, &circuit, &config, Some(&lengths)).unwrap();
        let signature_cells = layout.signature.as_slice().try_into().unwrap();
        let builder = BinaryCircuitBuilder::new().with_constant_folding();
        binary::compile(
            builder,
            layout.leaves,
            layout.roots,
            &layout.hashes,
            grouped,
            PRF_WORD_BUDGET,
            Some(signature_cells),
        )
        .unwrap()
        .0
    }

    /// A later change to the blocks of a hash, to the word additions or to the order of
    /// the calls can leave fewer than eight equal blocks. The key would still build,
    /// without the groups.
    #[test]
    fn a_payment_of_five_notes_groups_its_note_hashes() {
        let _guard = keygen_test_guard();
        let plain = binary_circuit::<5>(0).aligned_projection().unwrap();
        let grouped = binary_circuit::<5>(grouped_hashes(5))
            .aligned_projection()
            .unwrap();
        // `psi` is one compression and `rcm` is two. Eight calls of each make a group
        // of each compression.
        assert_eq!(grouped.groups, plain.groups + 3);
        assert_eq!(grouped.grouped_blocks, plain.grouped_blocks + 3 * 8);
        // The groups hold the inputs of the calls, which no other group does.
        assert!(grouped.grouped_slots > plain.grouped_slots);
        assert_eq!(grouped_hashes(2), 0);
    }

    /// The circuit builds the hashes of 5 notes in another order than the protocol makes
    /// them in. Each must still be the hash of its own preimage, bound to its own cells.
    ///
    /// This tests the prover only. Given a wrong preimage it stops at the binary claim, so
    /// no bad proof reaches the verifier here.
    #[test]
    fn proving_five_notes_fails_with_the_wrong_preimage_of_any_hash() {
        const N: usize = 5;
        let (mut wallet, authorization) = Wallet::with_bonsai_key();
        let witness: JoinSplitWitness<N> = wallet.witness();
        let qk = bonsai_qk(&authorization.public_key);
        let sk = NO_SPENDING_KEY;
        let circuit = BonsaiPayment::new(witness.viewing_key(), false, sk, qk, witness.notes());
        let preimages = preimages::capture_payment(&witness, &sk, &qk).unwrap();
        let signature = signature::witness(&authorization, false, &SIGHASH, 0);
        let columns = public_inputs(&witness.instance(SIGHASH), 0);
        let key = five_note_key();
        let prove =
            |preimages: &[Vec<u8>]| key.prove_circuit(&circuit, preimages, &signature, &columns);
        let honest = prove(&preimages).unwrap();
        assert!(key.key.verify(&instance_refs(&columns), &honest));
        let refusal = |preimages: &[Vec<u8>]| prove(preimages).map(|_| ()).unwrap_err();
        let calls = preimages.len();
        assert_eq!(calls, preimages::payment_lengths(N).len());
        for call in 0..calls {
            let mut changed = preimages.clone();
            let middle = changed[call].len() / 2;
            changed[call][middle] ^= 1;
            assert_eq!(refusal(&changed), BINARY_CLAIM_FAILS, "call {call}");
        }
        // Calls of one kind have the same length and the same gates, so only the cells
        // that each is bound to tell them apart. The first of a kind in the group is
        // `first` and `first + 1`. Exchange preimages inside the group, and between the
        // group and the calls before it.
        let first = calls - grouped_hashes(N);
        for (one, other) in [
            (first, first + 2),
            (first + 1, calls - 1),
            (first - 2, first),
            (first - 1, first + 1),
        ] {
            assert_eq!(preimages[one].len(), preimages[other].len());
            assert_ne!(preimages[one], preimages[other]);
            let mut exchanged = preimages.clone();
            exchanged.swap(one, other);
            assert_eq!(
                refusal(&exchanged),
                BINARY_CLAIM_FAILS,
                "calls {one} and {other}"
            );
        }
    }

    /// The order of the hashes is part of the key. A key that builds them in the order
    /// of the protocol checks the same statement and takes none of the proofs.
    #[test]
    fn keys_that_order_the_hashes_differently_refuse_the_proofs_of_each_other() {
        const N: usize = 5;
        let (mut wallet, authorization) = Wallet::with_bonsai_key();
        let witness: JoinSplitWitness<N> = wallet.witness();
        let instance = witness.instance(SIGHASH);
        let grouped = five_note_key();
        let plain = {
            let _guard = keygen_test_guard();
            BonsaiJoinSplitKey::<N>::compile_grouping(0).unwrap()
        };
        assert_ne!(grouped.key.key_digest(), plain.key.key_digest());
        let by_grouped = grouped.prove(&authorization, &witness, SIGHASH, 0).unwrap();
        let by_plain = plain.prove(&authorization, &witness, SIGHASH, 0).unwrap();
        assert!(grouped.verify(&instance, 0, &by_grouped));
        assert!(plain.verify(&instance, 0, &by_plain));
        assert!(!grouped.verify(&instance, 0, &by_plain));
        assert!(!plain.verify(&instance, 0, &by_grouped));
    }

    /// Each key matches its pinned digest and keeps its opening domain. A payment of
    /// 2 notes is close to the next domain, which would double its commitment.
    ///
    /// Set `ORCHARD_CIRCUIT_TEST_GENERATE_NEW_PROOF` to write new digests.
    #[test]
    fn keys_match_the_pinned_digests() {
        let _guard = keygen_test_guard();
        fn check<const N: usize>(name: &str, packed_words: usize, queries: [usize; 2]) {
            let key = BonsaiJoinSplitKey::<N>::compile().unwrap().key;
            // The occupied words can cross a query threshold without changing the
            // padded domain. Check this even when regenerating the key digests.
            assert_eq!(
                key.beep_query_counts(),
                queries,
                "{N}×{N} payment BEEP queries"
            );
            let digest = key.key_digest();
            if std::env::var_os("ORCHARD_CIRCUIT_TEST_GENERATE_NEW_PROOF").is_some() {
                let path = std::format!("src/circuit_data/circuit_description_{name}");
                fs::write(path, digest).expect("write the key digest");
                return;
            }
            assert_eq!(digest, pinned_digest(N));
            assert_eq!(key.packed_words(), packed_words);
        }
        check::<2>("ironwood_payment", 1 << 16, [37, 28]);
        check::<5>("ironwood_payment_5", 1 << 17, [36, 27]);
    }

    /// The signature check is built on a thread of its own, and the worker
    /// that builds the rest waits for it. With one worker that is every
    /// worker, so the thread must not need one. It gives the pinned key.
    #[cfg(feature = "multicore")]
    #[test]
    fn a_key_is_built_in_a_pool_of_one_worker() {
        let _guard = keygen_test_guard();
        let pool = maybe_rayon::ThreadPoolBuilder::new()
            .num_threads(1)
            .build()
            .expect("a pool of one worker");
        let key = pool.install(|| BonsaiJoinSplitKey::<2>::compile().unwrap().key);
        assert_eq!(key.key_digest(), pinned_digest(2));
    }

    /// A key is built whichever worker takes up which of its work. The
    /// binary circuit waits for parts that workers of the pool make, and a
    /// worker that waits for the pool takes up other work meanwhile. If a
    /// part did not keep off the pool, the worker that makes it could take
    /// up the work that waits for it, and then wait for itself for ever.
    ///
    /// That needs a part with blocks of many pages, which one that copies
    /// its blocks does not have, and a worker with nothing else to take up.
    /// So the key is built with no block made ahead, alone, in a pool of
    /// three. Before parts kept off the pool, the first key that a process
    /// built so never ended in 8 runs of 20, and its later ones always
    /// did. So this finds such a fault when it is run alone, and seldom
    /// among other tests. A build that never ends is reported here in
    /// place of being waited for.
    #[cfg(feature = "multicore")]
    #[test]
    fn a_key_whose_parts_build_their_own_blocks_is_built() {
        use std::{sync::mpsc, time::Duration};

        let _guard = keygen_test_guard();
        const BUILDS: usize = 8;
        let (built, all) = mpsc::channel();
        // A thread of its own, to give up on here if it never ends.
        std::thread::spawn(move || {
            let pool = maybe_rayon::ThreadPoolBuilder::new()
                .num_threads(3)
                .build()
                .expect("a pool of three workers");
            for _ in 0..BUILDS {
                let blocks = PrebuiltBlocks::new();
                let key = || BonsaiJoinSplitKey::<2>::compile_ahead([&blocks; 2], &[]);
                let digest = pool.install(key).unwrap().key.key_digest();
                // Nobody listens if the wait below has given up.
                let _ = built.send(digest);
            }
        });
        for build in 0..BUILDS {
            let digest = all
                .recv_timeout(Duration::from_secs(120))
                .unwrap_or_else(|_| panic!("build {build} of a key never ended"));
            assert_eq!(digest, pinned_digest(2));
        }
    }

    /// The lists of blocks to build ahead are the lists of the blocks that a
    /// payment's binary circuit builds: [`BLOCKS`] for a payment that groups
    /// no note hash, and [`GROUPED_BLOCKS`] for one that does. A list that
    /// is not costs time and changes no key. So does one with its blocks in
    /// another order, which is why the order is checked too. To write the
    /// lists anew, run this with `ORCHARD_CIRCUIT_TEST_GENERATE_NEW_PROOF`
    /// set.
    #[cfg(feature = "multicore")]
    #[test]
    fn the_blocks_built_ahead_are_the_blocks_of_the_circuit() {
        let _guard = keygen_test_guard();
        fn check<const N: usize>(name: &str, pinned: &[u8]) {
            // A record for each of the two builders, since which of them is
            // first to build a block differs from one run to the next.
            let records = [PrebuiltBlocks::recording(), PrebuiltBlocks::recording()];
            let [rest, check] = &records;
            let key = BonsaiJoinSplitKey::<N>::compile_ahead([rest, check], &[]).unwrap();
            assert_eq!(key.key.key_digest(), pinned_digest(N));
            drop(key);
            let list = binary::block_list([rest, check]);
            if std::env::var_os("ORCHARD_CIRCUIT_TEST_GENERATE_NEW_PROOF").is_some() {
                let path = std::format!(
                    "{}/src/circuit_data/binary_blocks_ironwood_payment{name}",
                    env!("CARGO_MANIFEST_DIR")
                );
                fs::write(path, &list).expect("write the list of blocks");
            } else {
                assert!(
                    list == pinned,
                    "the binary circuit builds other blocks than the list names, or in another \
                     order: write it anew"
                );
            }
            // Built ahead, each is copied, and none is left to build.
            let ahead = PrebuiltBlocks::recording();
            let key = BonsaiJoinSplitKey::<N>::compile_ahead([&ahead, &ahead], &list).unwrap();
            assert_eq!(key.key.key_digest(), pinned_digest(N));
            assert_eq!(ahead.unused(), 0);
            assert!(ahead.built().is_empty());
        }
        const { assert!(grouped_hashes(2) == 0 && grouped_hashes(5) != 0) };
        check::<2>("", BLOCKS);
        check::<5>("_grouped", GROUPED_BLOCKS);
    }

    pub(super) fn two_note_key() -> &'static BonsaiJoinSplitKey<2> {
        static KEY: OnceLock<BonsaiJoinSplitKey<2>> = OnceLock::new();
        KEY.get_or_init(|| {
            let _guard = keygen_test_guard();
            BonsaiJoinSplitKey::new().unwrap()
        })
    }

    pub(super) fn five_note_key() -> &'static BonsaiJoinSplitKey<5> {
        static KEY: OnceLock<BonsaiJoinSplitKey<5>> = OnceLock::new();
        KEY.get_or_init(|| {
            let _guard = keygen_test_guard();
            BonsaiJoinSplitKey::new().unwrap()
        })
    }

    // Conversion consumes the proving key. Share a separate verifier so that
    // tests can still exercise both verification paths.
    fn two_note_verifier() -> &'static BonsaiJoinSplitVerifier<2> {
        static VERIFIER: OnceLock<BonsaiJoinSplitVerifier<2>> = OnceLock::new();
        VERIFIER.get_or_init(|| {
            let _guard = keygen_test_guard();
            BonsaiJoinSplitKey::new().unwrap().into_verifier()
        })
    }

    fn prove_payment<const N: usize>(
        key: &BonsaiJoinSplitKey<N>,
        authorization: &BonsaiAuthorization,
        witness: &JoinSplitWitness<N>,
    ) -> Proof {
        let proof = key.prove(authorization, witness, SIGHASH, 0).unwrap();
        assert!(key.verify(&witness.instance(SIGHASH), 0, &proof));
        proof
    }

    /// Checks that the verifier rejects changes to a payment's public inputs.
    fn binds_every_public_input<const N: usize>(
        wallet: &mut Wallet,
        witness: &JoinSplitWitness<N>,
        proof: &Proof,
        verifier: &BonsaiJoinSplitVerifier<N>,
    ) {
        let instance = witness.instance(SIGHASH);
        assert!(verifier.verify(&instance, 0, proof));

        let other: JoinSplitWitness<N> = wallet.witness();
        let other = other.instance(SIGHASH);
        let mut changes = std::vec![witness.instance([0; SIGHASH_BYTES])];
        let mut change = |edit: &dyn Fn(&mut Instance<N>)| {
            let mut changed = instance.clone();
            edit(&mut changed);
            changes.push(changed);
        };
        change(&|changed| changed.anchor.root[0] ^= 1);
        change(&|changed| changed.value_balance = ValueSum::zero());
        change(&|changed| changed.nullifiers.swap(0, N - 1));
        for index in 0..N {
            let nullifier = Nullifier::dummy(&mut wallet.rng);
            change(&|changed| changed.nullifiers[index] = nullifier);
            change(&|changed| changed.commitments[index] = other.commitments[index]);
        }
        for (index, changed) in changes.iter().enumerate() {
            assert!(!verifier.verify(changed, 0, proof), "change {index}");
        }
        assert!(!verifier.verify(&instance, 1, proof));
        let mut bytes = proof.as_ref().to_vec();
        bytes.pop();
        assert!(!verifier.verify(&instance, 0, &Proof::new(bytes)));
    }

    #[test]
    fn a_payment_of_two_notes_binds_every_public_input() {
        let (mut wallet, authorization) = Wallet::with_bonsai_key();
        let witness = wallet.witness();
        let proof = prove_payment(two_note_key(), &authorization, &witness);
        binds_every_public_input(&mut wallet, &witness, &proof, two_note_verifier());
    }

    #[test]
    fn a_payment_of_five_notes_binds_every_public_input() {
        let (mut wallet, authorization) = Wallet::with_bonsai_key();
        let witness = wallet.witness();
        let key = {
            let _guard = keygen_test_guard();
            BonsaiJoinSplitKey::<5>::new().unwrap()
        };
        let proof = prove_payment(&key, &authorization, &witness);
        binds_every_public_input(&mut wallet, &witness, &proof, &key.into_verifier());
    }

    #[test]
    #[ignore = "collects release-mode payment timings"]
    fn benchmark_bonsai_payment_query_budget_baseline() {
        // Use enough observations to report the upper tail of nonce work.
        const SAMPLES: usize = 30;

        fn measure<const N: usize>() {
            use std::time::Instant;

            let key = BonsaiJoinSplitKey::<N>::new().unwrap();
            let (mut wallet, authorization) = Wallet::with_bonsai_key();
            let witness = wallet.witness();
            let instance = witness.instance(SIGHASH);

            for sample in 0..=SAMPLES {
                // Sample zero is a warm-up. Print it on the same stream as
                // HALO2_BITZ_OPENING_TIMINGS so the phases can be matched.
                let start = Instant::now();
                let proof = key.prove(&authorization, &witness, SIGHASH, 0).unwrap();
                let proving = start.elapsed();
                let start = Instant::now();
                assert!(key.verify(&instance, 0, &proof));
                let verifying = start.elapsed();
                std::eprintln!(
                    "bonsai_payment notes={N} sample={sample} bytes={} prove_ms={:.3} verify_ms={:.3}",
                    proof.as_ref().len(),
                    proving.as_secs_f64() * 1e3,
                    verifying.as_secs_f64() * 1e3,
                );
            }
        }

        measure::<2>();
        measure::<5>();
    }

    /// The parts of an honest payment of 2 notes, for tests that change one of them.
    struct Honest {
        witness: JoinSplitWitness<2>,
        authorization: BonsaiAuthorization,
        circuit: BonsaiPayment<2>,
        preimages: Vec<Vec<u8>>,
        columns: Vec<Vec<Fp>>,
    }

    impl Honest {
        fn new() -> Self {
            let (mut wallet, authorization) = Wallet::with_bonsai_key();
            let witness = wallet.witness();
            Self::spending(witness, authorization)
        }

        fn spending(witness: JoinSplitWitness<2>, authorization: BonsaiAuthorization) -> Self {
            Self::authorized(witness, None, authorization)
        }

        /// A payment that claims the authority of `sk`.
        fn by_sk(witness: JoinSplitWitness<2>, sk: &SpendingKey) -> Self {
            Self::authorized(witness, Some(*sk.to_bytes()), NO_SIGNATURE)
        }

        fn authorized(
            witness: JoinSplitWitness<2>,
            sk: Option<[u8; KEY_BYTES]>,
            authorization: BonsaiAuthorization,
        ) -> Self {
            let by_sk = sk.is_some();
            let sk = sk.unwrap_or(NO_SPENDING_KEY);
            let qk = bonsai_qk(&authorization.public_key);
            Self {
                circuit: BonsaiPayment::new(witness.viewing_key(), by_sk, sk, qk, witness.notes()),
                preimages: preimages::capture_payment(&witness, &sk, &qk).unwrap(),
                columns: public_inputs(&witness.instance(SIGHASH), 0),
                witness,
                authorization,
            }
        }

        fn mock(&self) -> MockProver<Fp> {
            MockProver::run(payment_row_log(2), &self.circuit, self.columns.clone()).unwrap()
        }

        /// Proves this payment with `signature` as the inputs of the signature gates, without
        /// the checks of [`BonsaiJoinSplitKey::prove`]. Returns whether the proof verifies, or the
        /// error that the prover stopped with.
        fn proves(&self, key: &BonsaiJoinSplitKey<2>, signature: &[bool]) -> Result<bool, String> {
            key.prove_circuit(&self.circuit, &self.preimages, signature, &self.columns)
                .map(|proof| key.key.verify(&instance_refs(&self.columns), &proof))
        }
    }

    /// The error of a prover whose witness breaks a binary gate, or the binding of a cell to
    /// the binary trace. Hinoki reports it at the first check that reads the binary claim,
    /// after the field circuit has taken the witness, so nothing else refuses a payment that
    /// stops here.
    const BINARY_CLAIM_FAILS: &str =
        "ring switch failed, as when a binary gate or cell binding does not hold";

    #[test]
    fn rejects_a_valid_raw_proof_with_a_repeated_nullifier() {
        // The bare relation lets one note fill two inputs. Only the checks around it
        // refuse that, when proving and when verifying.
        let (mut wallet, authorization) = Wallet::with_bonsai_key();
        let inputs = core::array::from_fn(|_| wallet.input(0));
        let witness = wallet.spend(inputs, 1).unwrap();
        let key = two_note_key();
        assert!(key.prove(&authorization, &witness, SIGHASH, 0).is_err());

        let honest = Honest::spending(witness, authorization);
        let instances = instance_refs(&honest.columns);
        let signature = signature::witness(&honest.authorization, false, &SIGHASH, 0);
        let paths = paths(&honest.circuit.inputs).unwrap();
        let inputs = (key.recipe).witness_inputs(&paths, &honest.preimages, &signature);
        let raw = key
            .key
            .prove_circuit_with_binary(&honest.circuit, &instances, &inputs.unwrap())
            .unwrap();
        assert!(key.key.verify(&instances, &raw));
        let raw = Proof::new(raw.to_bytes());
        let instance = honest.witness.instance(SIGHASH);
        assert!(!key.verify(&instance, 0, &raw));
        assert!(!two_note_verifier().verify(&instance, 0, &raw));
    }

    #[test]
    fn takes_only_a_signature_by_the_key_of_the_addresses() {
        let honest = Honest::new();
        let key = two_note_key();
        let witness =
            |authorization: &_, sighash| signature::witness(authorization, false, &sighash, 0);
        let proved = honest.proves(key, &witness(&honest.authorization, SIGHASH));
        assert_eq!(proved, Ok(true));
        // Each payment below has a witness that the field circuit takes, so only the binary
        // claim may refuse it: the binding of `qk`, of `SigHash` or of the signature's result.
        let refusal =
            |payment: &Honest, signature: &[bool]| payment.proves(key, signature).unwrap_err();

        // Someone who knows the viewing key signs with a key of their own.
        let thief = bonsai_authorization(&SpendingKey::from_bytes([7; 32]).unwrap(), 0..5);
        assert!(key.prove(&thief, &honest.witness, SIGHASH, 0).is_err());
        assert_eq!(
            refusal(&honest, &witness(&thief, SIGHASH)),
            BINARY_CLAIM_FAILS
        );

        // The signature is over another transaction, whose digest differs in one word. The
        // gates can check it against either digest.
        for word in 0..SIGHASH_WORDS {
            let mut sighash = SIGHASH;
            sighash[word * SIGHASH_WORD_BYTES] ^= 1;
            let other = Honest {
                columns: public_inputs(&honest.witness.instance(sighash), 0),
                ..Honest::new()
            };
            let authorization = &honest.authorization;
            assert!(
                key.prove(authorization, &honest.witness, sighash, 0)
                    .is_err()
            );
            for checked in [SIGHASH, sighash] {
                let error = refusal(&other, &witness(authorization, checked));
                assert_eq!(error, BINARY_CLAIM_FAILS);
            }
        }

        // A signature that fails to verify: one changed bit in its randomizer, in its
        // first FORS secret, in a one-time signature and in the last path.
        for byte in [0, 18, SIGNATURE_BYTES / 2, SIGNATURE_BYTES - 1] {
            let mut changed = honest.authorization.clone();
            changed.signature[byte] ^= 1;
            assert_eq!(
                refusal(&honest, &witness(&changed, SIGHASH)),
                BINARY_CLAIM_FAILS,
                "signature byte {byte}"
            );
        }
    }

    #[test]
    fn a_spending_key_pays_without_a_signature() {
        fn check<const N: usize>(key: &BonsaiJoinSplitKey<N>) {
            let mut wallet = Wallet::new();
            let witness = wallet.witness();
            let proof = key.prove_with_spending_key(&wallet.sk, &witness, SIGHASH, 3);
            let proof = proof.unwrap();
            assert!(key.verify(&witness.instance(SIGHASH), 3, &proof));
            assert!(!key.verify(&witness.instance(SIGHASH), 4, &proof));
            assert!(!key.verify(&witness.instance([0; SIGHASH_BYTES]), 3, &proof));
        }
        check(two_note_key());
        check(five_note_key());
    }

    /// Every key of the inputs has to derive from the spending key. So the `sk` that a
    /// wallet's Bonsai key also derives from can't pay from an address of that key.
    #[test]
    fn a_spending_key_pays_only_from_its_own_addresses() {
        let key = two_note_key();
        let no_signature = signature::witness(&NO_SIGNATURE, true, &SIGHASH, 0);
        let wallet = Wallet::new();
        let pays = |fvk: FullViewingKey| {
            let mut wallet = Wallet::with_viewing_key(wallet.sk, fvk, StdRng::seed_from_u64(2));
            let honest = Honest::by_sk(wallet.witness(), &wallet.sk);
            let proved = honest.proves(key, &no_signature) == Ok(true);
            assert_eq!(honest.mock().verify().is_ok(), proved);
            proved
        };
        assert!(pays(wallet.fvk.clone()));
        assert!(!pays(Wallet::with_bonsai_key().0.fvk));

        // Another wallet's `ak`, `nk` or `rivk_ext`.
        let other = FullViewingKey::from(&SpendingKey::from_bytes([7; 32]).unwrap()).to_bytes();
        for part in 0..3 {
            let mut keys = wallet.fvk.to_bytes();
            let part = part * KEY_BYTES..(part + 1) * KEY_BYTES;
            keys[part.clone()].copy_from_slice(&other[part.clone()]);
            assert!(
                !pays(FullViewingKey::from_bytes(&keys).unwrap()),
                "{part:?}"
            );
        }
    }

    /// The choice is one bit that the field circuit and the signature gates share. Without
    /// the spending key or a valid signature, neither value of it gives a proof.
    #[test]
    fn refuses_a_payment_with_neither_authorization() {
        let key = two_note_key();
        let mut honest = Honest::new();
        honest.authorization.signature[0] ^= 1;
        let refusal = |honest: &Honest, by_sk| {
            let signature = signature::witness(&honest.authorization, by_sk, &SIGHASH, 0);
            honest.proves(key, &signature)
        };
        assert_eq!(refusal(&honest, false), Err(BINARY_CLAIM_FAILS.into()));
        // Only the gates hear that a spending key authorizes it, and then both do.
        assert_eq!(refusal(&honest, true), Err(BINARY_CLAIM_FAILS.into()));
        honest.circuit.by_sk = Value::known(true);
        assert_ne!(refusal(&honest, true), Ok(true));
        assert!(honest.mock().verify().is_err());

        // The spending key derives these inputs, but the gates hear that a signature does.
        let mut wallet = Wallet::new();
        let honest = Honest::by_sk(wallet.witness(), &wallet.sk);
        assert_eq!(refusal(&honest, true), Ok(true));
        assert_eq!(refusal(&honest, false), Err(BINARY_CLAIM_FAILS.into()));
    }

    /// Two wallets that share a transaction each sign for their own inputs.
    #[test]
    fn a_signature_authorizes_only_the_inputs_in_its_range() {
        let (wallet, _) = Wallet::with_bonsai_key();
        let mut honest = Honest::new();
        let instance = honest.witness.instance(SIGHASH);
        let mut proves = |inputs: Range<u16>, first: u16| {
            honest.authorization = bonsai_authorization(&wallet.sk, inputs);
            honest.columns = public_inputs(&instance, first);
            let signature = signature::witness(&honest.authorization, false, &SIGHASH, first);
            honest.proves(two_note_key(), &signature)
        };
        for (inputs, first) in [(3..6, 3), (3..6, 4), (65_533..65_535, 65_533)] {
            assert_eq!(
                proves(inputs.clone(), first),
                Ok(true),
                "{inputs:?} {first}"
            );
        }
        for (inputs, first) in [
            // One input before the range, and one after it.
            (3..6, 2),
            (3..6, 5),
            // The end of the statement's inputs doesn't wrap to zero.
            (0..65_535, 65_534),
            (0..65_535, 65_535),
            // Ranges with no input.
            (3..3, 3),
            (Range { start: 6, end: 3 }, 4),
        ] {
            let refusal = proves(inputs.clone(), first).unwrap_err();
            assert_eq!(refusal, BINARY_CLAIM_FAILS, "{inputs:?} {first}");
        }

        // The gates check the public position, so a payment at 2 can't pass as one at 3.
        honest.authorization = bonsai_authorization(&wallet.sk, 3..6);
        honest.columns = public_inputs(&instance, 2);
        let signature = signature::witness(&honest.authorization, false, &SIGHASH, 3);
        assert!(honest.proves(two_note_key(), &signature).is_err());
    }

    /// This key is the only one built with private advice inlining, which rewrites the
    /// field gates. Replace the choice, and one assignment of each kind on the way from `qk`,
    /// `ak` and `nk` to `rivk_ext` and from `sk` to `ask`. Require that the key refuses the
    /// payment that relies on it.
    ///
    /// The cells that accumulate the nibbles of a word are left out. The key substitutes
    /// most of them out of its gates, so replacing one of those changes nothing that it reads.
    #[cfg(feature = "test-rigidity")]
    #[test]
    fn refuses_a_replaced_value_on_the_way_to_the_keys() {
        // The nibbles of the four words of `qk` come first in the hash that gives
        // `rivk_ext`, then those of `ak` and of `nk`.
        const WORD_NIBBLES: usize = 16;
        const KEY_NIBBLES: usize = 4 * WORD_NIBBLES;
        // The three digests that `sk` gives, and their reductions, come before that hash's. A
        // digest has 8 words, and a reduction has a quotient of 5 and a remainder of 4.
        const AFTER_SK: usize = 3;

        let key = two_note_key();
        let refuses = |honest: Honest, by_sk, replaced: &[(&str, usize)]| {
            let signature = signature::witness(&honest.authorization, by_sk, &SIGHASH, 0);
            assert_eq!(honest.proves(key, &signature), Ok(true));
            let (_, sites) = rigidity::sites(|| honest.mock());
            for &(site, nth) in replaced {
                let assignment = sites
                    .iter()
                    .enumerate()
                    .filter(|(_, name)| name.as_str() == site)
                    .nth(nth)
                    .map(|(index, _)| index)
                    .expect("the site is assigned");
                let (proved, lie) =
                    rigidity::lie(assignment, || honest.proves(key, &signature) == Ok(true));
                assert!(lie.is_some(), "{site} {nth} was not replaced");
                assert!(!proved, "{site} {nth}");
            }
        };
        let signed = [
            ("authorized by sk", 0),
            // The witnessed keys, a bit of their range checks, and the check that `ak` is
            // below the modulus.
            ("ak", 0),
            ("nk", 0),
            ("qk", 0),
            ("decomposition bit", 0),
            ("complement limb", 0),
            ("limb carry", 0),
            // A nibble of each key in the hash.
            ("encoded nibble", 0),
            ("encoded nibble", KEY_NIBBLES),
            ("encoded nibble", 2 * KEY_NIBBLES),
            // The digest, and its reduction to `rivk_ext`.
            ("binary BLAKE2b digest word", AFTER_SK * 8),
            ("quotient limb", AFTER_SK * 5),
            ("remainder limb", AFTER_SK * 4),
        ];
        refuses(Honest::new(), false, &signed);

        let mut wallet = Wallet::new();
        let by_sk = [
            ("authorized by sk", 0),
            ("preimage nibble", 0),
            ("binary BLAKE2b digest word", 0),
            ("quotient limb", 0),
            ("remainder limb", 0),
        ];
        refuses(Honest::by_sk(wallet.witness(), &wallet.sk), true, &by_sk);
    }

    #[test]
    fn rejects_a_qk_that_does_not_give_the_keys_of_the_inputs() {
        let mut honest = Honest::new();
        honest.mock().assert_satisfied();
        let mut qk = bonsai_qk(&honest.authorization.public_key);
        qk[0] ^= 1;
        honest.circuit.qk = Value::known(qk);
        assert!(honest.mock().verify().is_err());
    }

    #[test]
    fn rejects_a_noncanonical_ak() {
        // This wallet derived `rivk_ext` from `ak` with its top bit set. Its external
        // incoming viewing key hashes the other 255 bits, so in a spend of external notes
        // only the range check of `ak` can reject those bytes.
        let (wallet, authorization) = Wallet::with_bonsai_key();
        let qk = bonsai_qk(&authorization.public_key);
        let mut keys = wallet.fvk.to_bytes();
        let mut ak: [u8; 32] = keys[..32].try_into().unwrap();
        let spend = |ak: [u8; 32], keys: &mut [u8; 96]| {
            let digest = blake2b_simd::Params::new()
                .personal(PRF_EXPAND_PERSONALIZATION)
                .to_state()
                .update(&qk)
                .update(&[QK_RIVK_DOMAIN])
                .update(&ak)
                .update(&keys[32..64])
                .finalize();
            let rivk: Scalar = to_scalar(*digest.as_array());
            keys[64..].copy_from_slice(&rivk.to_repr());
            let fvk = FullViewingKey::from_bytes(keys).unwrap();
            let mut wallet = Wallet::with_viewing_key(wallet.sk, fvk, StdRng::seed_from_u64(2));
            let dummy = JoinSplitWitness::<2>::dummy_input(&wallet.fvk, &mut wallet.rng);
            let witness = wallet.spend([wallet.input(0), dummy], 1).unwrap();
            let mut honest = Honest::spending(witness, authorization.clone());
            honest.circuit.ak = Value::known(ak);
            honest.mock().verify()
        };
        assert_eq!(spend(ak, &mut keys), Ok(()));
        ak[31] |= 0x80;
        assert!(spend(ak, &mut keys).is_err());
    }
}
