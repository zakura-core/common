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
    BALANCE_ROW, RAISED_FOLD_PROFILE, ROOT_LIMBS, SIGHASH_COLUMN, WIDE_FOLD_PROFILE, binary,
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

/// Circuit domain size for a payment of `notes` inputs and outputs. All its BLAKE2b is in
/// the binary circuit, so 2 notes fit in fewer rows than [`row_log`] leaves for a layout
/// that checks BLAKE2b in its gates.
const fn payment_row_log(notes: usize) -> u32 {
    match notes {
        2 => 13,
        _ => row_log(notes, notes),
    }
}

/// How the binary circuit of a payment checks the additions of its delegated PRFexpand
/// calls: with temporary carries, as its signature check does. The calls then take no
/// word addition, and their compressions are blocks of the kind that the check copies.
const ADDITIONS: binary::Additions = binary::Additions::TemporaryCarries;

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
        // The signature check is the last part of the binary circuit and
        // most of it, and it reads nothing of the parts before it. Build it
        // on another worker from the start, for the binary circuit to
        // append when it gets there.
        #[cfg(feature = "multicore")]
        {
            let blocks = PrebuiltBlocks::new();
            let key = Self::compile_ahead([&blocks, &blocks], BLOCKS);
            // The key's circuit has its copies of the blocks. Freeing the
            // blocks takes a part of a millisecond, on a worker that has
            // nothing else to do, and the key is not kept for it.
            maybe_rayon::spawn(move || drop(blocks));
            key
        }
        #[cfg(not(feature = "multicore"))]
        Self::compile_with(
            || binary::paths::<N>(BinaryCircuitBuilder::new().with_constant_folding(), true),
            || None,
            ADDITIONS,
        )
    }

    /// [`Self::compile`], with the blocks of `list` built ahead in the first
    /// of `blocks`. The membership paths and the hashes copy the first, and
    /// the signature check the second, which a build gives the same blocks.
    /// A test gives each a record of its own, to see what each builds.
    #[cfg(feature = "multicore")]
    fn compile_ahead([blocks, check]: [&PrebuiltBlocks; 2], list: &[u8]) -> Result<Self, String> {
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
        let signature = Early::new(|| {
            ahead.wait();
            binary::signature(part_builder(check), N as u16)
        });
        // The membership paths are the first part of the binary circuit, and
        // their gates do not depend on where the field circuit puts its
        // cells. Another worker builds them from the start. Only the binary
        // circuit waits for them: they can take longer than the field
        // circuit takes to be synthesized, and its field side goes on then.
        let paths = Early::new(|| {
            ahead.wait();
            binary::paths::<N>(part_builder(blocks), true)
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
            let key = || Self::compile_with(|| paths.take(), || signature.take().ok(), ADDITIONS);
            maybe_rayon::join(key, || paths.run()).0
        })
    }

    /// [`Self::compile`], asking `paths` for the membership paths when the
    /// binary circuit is built, and `signature` for the signature check
    /// when the binary circuit has come to it. Every key has the delegated
    /// hashes of [`ADDITIONS`]. A test builds one with others.
    fn compile_with(
        paths: impl FnOnce() -> Result<binary::Paths, &'static str> + Send,
        signature: impl FnOnce() -> Option<binary::Signature> + Send,
        additions: binary::Additions,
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
                    additions,
                    Some(signature_cells),
                )?;
                recipe = Some(made);
                Ok(binary)
            },
            if N == 5 {
                RAISED_FOLD_PROFILE
            } else {
                WIDE_FOLD_PROFILE
            },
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
            &BonsaiPayment::new(
                witness.viewing_key(),
                by_sk,
                sk,
                qk,
                witness.one_time_key(),
                witness.notes(),
            ),
            &preimages::capture_payment(witness, by_sk, &sk, &qk)?,
            &signature::witness(authorization, by_sk, &sighash, first_input),
            &public_inputs(&witness.instance(sighash), first_input),
        )
        .map(|proof| Proof::new(proof.to_bytes()))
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
        let instances = instance_refs(columns);
        if !self.accepts(&instances) {
            return Err("invalid payment public inputs".into());
        }
        let inputs = self
            .recipe
            .witness_inputs(&paths(&circuit.inputs)?, preimages, signature)?;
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
        super::PRF_WORD_BUDGET,
        *,
    };
    #[cfg(feature = "test-rigidity")]
    use crate::backend::halo2_gadgets::utilities::hinoki::rigidity;
    #[cfg(feature = "recovery-fingerprint")]
    use crate::pq_shielded::fingerprint::Exports;
    use crate::{
        backend::{
            ff::PrimeField,
            halo2_proofs::{circuit::Value, dev::MockProver},
        },
        hardware_wallet::QK_RIVK_DOMAIN,
        note::{Nullifier, PRF_EXPAND_PERSONALIZATION},
        pq_shielded::ironwood_joinsplit::tests::wallet::{
            REFUND, SIGHASH, Wallet, bonsai_authorization,
        },
        pq_shielded::stored,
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
                ADDITIONS,
                Some(signature_cells),
            )
            .unwrap();
            let mut bound: Vec<_> = compiled.bindings().collect();
            expected.sort_unstable();
            bound.sort_unstable();
            assert_eq!(bound, expected);
        }
        check::<2>();
        check::<5>();
    }

    /// The binary circuit of a payment of `N` notes that checks the additions of its
    /// delegated hashes as `additions` says.
    fn binary_circuit<const N: usize>(additions: binary::Additions) -> hinoki::BinaryCircuit {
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
            additions,
            Some(signature_cells),
        )
        .unwrap()
        .0
    }

    /// The delegated hashes are most of what a payment commits beside its signature
    /// check. With temporary carries they take fewer bits than with word additions
    /// or with a gate for each carry, and the same inputs: the bits of the preimages.
    #[test]
    fn the_hashes_of_a_payment_take_fewer_bits_with_temporary_carries() {
        let _guard = keygen_test_guard();
        fn check<const N: usize>() {
            let temporary = binary_circuit::<N>(ADDITIONS);
            // No product of a temporary carry reads another, or the hashes would
            // keep the circuit from an aligned projection.
            assert!(temporary.aligned_projection().is_some());
            for words in [PRF_WORD_BUDGET, 0] {
                let other = binary_circuit::<N>(binary::Additions::Words(words));
                assert_eq!(temporary.input_count(), other.input_count());
                assert!(temporary.bit_count() < other.bit_count(), "{words} words");
            }
        }
        check::<2>();
        check::<5>();
    }

    /// Each delegated hash is the hash of its own preimage, bound to its own cells.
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
        let circuit =
            BonsaiPayment::new(witness.viewing_key(), false, sk, qk, None, witness.notes());
        let preimages = preimages::capture_payment(&witness, false, &sk, &qk).unwrap();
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
        // that each is bound to tell them apart: two of the calls on `sk`, the two
        // that give a `rivk`, and the `psi` and `rcm` calls of two notes, which follow
        // the five calls for the keys in turn.
        let notes = preimages::payment_lengths(0).len();
        for (one, other) in [
            (0, 1),
            (notes - 3, notes - 2),
            (notes, notes + 2),
            (notes + 1, calls - 1),
            (notes + 3, calls - 3),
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

    /// How the additions of the hashes are checked is part of the key. A key that checks
    /// them as words checks the same statement and takes none of the proofs.
    #[test]
    fn keys_that_check_the_additions_differently_refuse_the_proofs_of_each_other() {
        const N: usize = 2;
        let (mut wallet, authorization) = Wallet::with_bonsai_key();
        let witness: JoinSplitWitness<N> = wallet.witness();
        let instance = witness.instance(SIGHASH);
        let temporary = two_note_key();
        let words = {
            let _guard = keygen_test_guard();
            BonsaiJoinSplitKey::<N>::compile_with(
                || binary::paths::<N>(BinaryCircuitBuilder::new().with_constant_folding(), true),
                || None,
                binary::Additions::Words(PRF_WORD_BUDGET),
            )
            .unwrap()
        };
        assert_ne!(temporary.key.key_digest(), words.key.key_digest());
        let prove =
            |key: &BonsaiJoinSplitKey<N>| key.prove(&authorization, &witness, SIGHASH, 0).unwrap();
        let (by_temporary, by_words) = (prove(temporary), prove(&words));
        assert!(temporary.verify(&instance, 0, &by_temporary));
        assert!(words.verify(&instance, 0, &by_words));
        assert!(!temporary.verify(&instance, 0, &by_words));
        assert!(!words.verify(&instance, 0, &by_temporary));
    }

    /// A key that one builder makes, with no part built apart and no block built
    /// ahead, is the pinned key. So the signature check that is built on its own is
    /// the one that the circuit would build after its hashes.
    #[test]
    fn a_key_built_in_one_builder_is_the_pinned_key() {
        let _guard = keygen_test_guard();
        fn check<const N: usize>() {
            let key = BonsaiJoinSplitKey::<N>::compile_with(
                || binary::paths::<N>(BinaryCircuitBuilder::new().with_constant_folding(), true),
                || None,
                ADDITIONS,
            )
            .unwrap();
            assert_eq!(key.key.key_digest(), pinned_digest(N));
        }
        check::<2>();
        check::<5>();
    }

    /// Each key matches its pinned digest and keeps its opening domain. A payment of
    /// 2 notes is close to the next domain, which would double its commitment.
    ///
    /// Set `ORCHARD_CIRCUIT_TEST_GENERATE_NEW_PROOF` to write new digests.
    #[test]
    fn keys_match_the_pinned_digests() {
        let _guard = keygen_test_guard();
        fn check<const N: usize>(
            name: &str,
            packed_words: usize,
            queries: [usize; 2],
            fold_work: [usize; 2],
        ) {
            let key = BonsaiJoinSplitKey::<N>::compile().unwrap().key;
            // The occupied words can cross a query threshold without changing the
            // padded domain. Check this even when regenerating the key digests.
            assert_eq!(
                key.beep_query_counts(),
                queries,
                "{N}×{N} payment BEEP queries"
            );
            // The work of a fold follows from the key's size and its raise.
            assert_eq!(
                key.beep_fold_work(),
                fold_work,
                "{N}×{N} payment BEEP fold work"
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
        check::<2>("ironwood_payment", 1 << 16, [37, 28], [14, 11]);
        check::<5>("ironwood_payment_5", 1 << 17, [35, 27], [14, 11]);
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

    /// The list of blocks to build ahead is the list of the blocks that a
    /// payment's binary circuit builds, of either size. A list that is not
    /// costs time and changes no key. So does one with its blocks in another
    /// order, which is why the order is checked too. To write the list anew,
    /// run this with `ORCHARD_CIRCUIT_TEST_GENERATE_NEW_PROOF` set.
    #[cfg(feature = "multicore")]
    #[test]
    fn the_blocks_built_ahead_are_the_blocks_of_the_circuit() {
        let _guard = keygen_test_guard();
        fn check<const N: usize>(write: bool) {
            // A record for each of the two builders, since which of them is
            // first to build a block differs from one run to the next.
            let records = [PrebuiltBlocks::recording(), PrebuiltBlocks::recording()];
            let [rest, check] = &records;
            let key = BonsaiJoinSplitKey::<N>::compile_ahead([rest, check], &[]).unwrap();
            assert_eq!(key.key.key_digest(), pinned_digest(N));
            drop(key);
            let list = binary::block_list([rest, check]);
            if std::env::var_os("ORCHARD_CIRCUIT_TEST_GENERATE_NEW_PROOF").is_some() {
                // The other size is checked against the new list in the next run.
                if write {
                    let path = std::format!(
                        "{}/src/circuit_data/binary_blocks_ironwood_payment",
                        env!("CARGO_MANIFEST_DIR")
                    );
                    fs::write(path, &list).expect("write the list of blocks");
                }
            } else {
                assert!(
                    list == BLOCKS,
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
        // The list is that of 2 notes. One of 5 notes builds the same blocks.
        check::<2>(true);
        check::<5>(false);
    }

    const TWO_NOTE_PROOF_PATH: &str =
        "src/circuit_data/circuit_proof_test_case_ironwood_payment.bin";
    const FIVE_NOTE_PROOF_PATH: &str =
        "src/circuit_data/circuit_proof_test_case_ironwood_payment_5.bin";
    /// The stored case of each key: its public columns and a proof of them.
    const TWO_NOTE_CASE: &[u8] =
        include_bytes!("../../../../../circuit_data/circuit_proof_test_case_ironwood_payment.bin");
    const FIVE_NOTE_CASE: &[u8] = include_bytes!(
        "../../../../../circuit_data/circuit_proof_test_case_ironwood_payment_5.bin"
    );

    /// The pinned key accepts its stored case. Setting
    /// `ORCHARD_CIRCUIT_TEST_GENERATE_NEW_PROOF` proves the case again and writes it.
    fn stored_proof_verifies<const N: usize>(key: &BonsaiJoinSplitKey<N>, path: &str, file: &[u8]) {
        let Some(case) = stored::Case::read(file) else {
            let (mut wallet, authorization) = Wallet::with_bonsai_key();
            let witness: JoinSplitWitness<N> = wallet.witness();
            let proof = prove_payment(key, &authorization, &witness);
            let columns = public_inputs(&witness.instance(SIGHASH), 0);
            stored::Case::write(path, &columns, proof.as_ref());
            return;
        };
        let instances = instance_refs(&case.columns);
        assert!(key.accepts(&instances));
        let proof = HinokiProof::from_bytes(&key.key, &case.proof).expect("the proof decodes");
        assert_eq!(proof.to_bytes(), case.proof);
        assert!(key.key.verify(&instances, &proof));
        let mut changed = case.columns.clone();
        changed[SIGHASH_COLUMN][0] += Fp::from(1);
        assert!(!key.key.verify(&instance_refs(&changed), &proof));
    }

    #[test]
    fn the_stored_payment_of_two_notes_verifies() {
        stored_proof_verifies(two_note_key(), TWO_NOTE_PROOF_PATH, TWO_NOTE_CASE);
    }

    #[test]
    fn the_stored_payment_of_five_notes_verifies() {
        stored_proof_verifies(five_note_key(), FIVE_NOTE_PROOF_PATH, FIVE_NOTE_CASE);
    }

    /// The verifier's run on the stored case of each key, as a Lean fixture, and the key
    /// file. `pq_shielded::fingerprint` says where they go.
    #[cfg(feature = "recovery-fingerprint")]
    #[test]
    fn recovery_fingerprint_payment() {
        fn export<const N: usize>(name: &'static str, stem: &'static str, file: &[u8]) {
            // The key of this size, by the same rule as the shared keys of the other tests.
            let key = {
                let _guard = keygen_test_guard();
                BonsaiJoinSplitKey::<N>::new().unwrap()
            };
            let exports = Exports {
                name,
                stem,
                pinned: pinned_digest(N),
            };
            let Some(case) = stored::Case::read(file) else {
                return;
            };
            exports.accepted(&key.key, &case.columns, &case.proof);
            exports.key_file(&key.key);
        }
        export::<2>("Payment", "payment", TWO_NOTE_CASE);
        export::<5>("Payment5", "payment_5", FIVE_NOTE_CASE);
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

    /// A payment spends notes of the external key and of a one-time key together, whichever
    /// of the spending key and the Bonsai key authorizes it.
    #[test]
    fn a_payment_spends_the_notes_of_a_one_time_key() {
        fn check<const N: usize>(key: &BonsaiJoinSplitKey<N>) {
            let (wallet, authorization) = Wallet::with_bonsai_key();
            let mut wallet = wallet.with_one_time_key(REFUND);
            let witness = wallet.witness();
            prove_payment(key, &authorization, &witness);

            let mut wallet = Wallet::new().with_one_time_key(REFUND);
            let witness: JoinSplitWitness<N> = wallet.witness();
            let instance = witness.instance(SIGHASH);
            let proof = (key.prove_with_spending_key(&wallet.sk, &witness, SIGHASH, 0)).unwrap();
            assert!(key.verify(&instance, 0, &proof));
        }
        check(two_note_key());
        check(five_note_key());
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

    #[cfg(feature = "benchmark-slab-layout")]
    fn compile_slab_key<const N: usize>(committed: bool) -> BonsaiJoinSplitKey<N> {
        BonsaiJoinSplitKey::compile_with(
            || {
                let circuit = BinaryCircuitBuilder::new()
                    .with_constant_folding()
                    .with_benchmark_slab_layout();
                #[cfg(feature = "benchmark-committed-carries")]
                let circuit = if committed {
                    circuit.with_benchmark_committed_carries()
                } else {
                    circuit
                };
                #[cfg(not(feature = "benchmark-committed-carries"))]
                assert!(!committed, "enable the committed-carry benchmark feature");
                binary::paths::<N>(circuit, true)
            },
            || None,
            ADDITIONS,
        )
        .unwrap()
    }

    #[cfg(feature = "benchmark-slab-layout")]
    #[test]
    fn slab_layout_proofs_use_their_own_keys() {
        let _guard = keygen_test_guard();
        fn check<const N: usize>(carry: bool, plain: BonsaiJoinSplitKey<N>) {
            let main = plain;
            let slabs = compile_slab_key::<N>(carry);
            assert_ne!(main.key.key_digest(), slabs.key.key_digest());
            let (mut wallet, authorization) = Wallet::with_bonsai_key();
            let witness = wallet.witness();
            let instance = witness.instance(SIGHASH);
            let prove = |key: &BonsaiJoinSplitKey<N>| {
                key.prove(&authorization, &witness, SIGHASH, 0).unwrap()
            };
            let (main_proof, slab_proof) = (prove(&main), prove(&slabs));
            assert!(main.verify(&instance, 0, &main_proof));
            assert!(slabs.verify(&instance, 0, &slab_proof));
            assert!(!main.verify(&instance, 0, &slab_proof));
            assert!(!slabs.verify(&instance, 0, &main_proof));
        }

        check(false, BonsaiJoinSplitKey::<2>::new().unwrap());
        check(false, BonsaiJoinSplitKey::<5>::new().unwrap());
        #[cfg(feature = "benchmark-committed-carries")]
        {
            check(true, compile_committed_carry_key::<2>());
            check(true, compile_committed_carry_key::<5>());
        }
    }

    #[cfg(feature = "benchmark-slab-layout")]
    #[test]
    #[ignore = "measures release-mode payment proofs with the slab layout"]
    fn benchmark_bonsai_slab_layout() {
        use std::{env, time::Instant};

        fn measure<const N: usize>() {
            const PROVE_SAMPLES: usize = 6;
            const VERIFY_WARMUPS: usize = 5;
            const VERIFY_SAMPLES: usize = 60;

            let layout = env::var("SLAB_BENCH_LAYOUT").unwrap();
            let operation = env::var("SLAB_BENCH_OPERATION").unwrap();
            let carry = match env::var("HINOKI_BENCH_CARRY_LAYOUT").as_deref() {
                Ok("committed") => true,
                Ok("temporary") | Err(_) => false,
                Ok(other) => panic!("unsupported carry layout {other}"),
            };
            #[cfg(not(feature = "benchmark-committed-carries"))]
            assert!(!carry, "enable the committed-carry benchmark feature");
            let key = match layout.as_str() {
                #[cfg(feature = "benchmark-committed-carries")]
                "main" if carry => compile_committed_carry_key::<N>(),
                "main" => BonsaiJoinSplitKey::<N>::new().unwrap(),
                "slab" => compile_slab_key::<N>(carry),
                _ => panic!("expected main or slab"),
            };
            let (mut wallet, authorization) = Wallet::with_bonsai_key();
            let witness = wallet.witness();
            let instance = witness.instance(SIGHASH);
            let prove = || key.prove(&authorization, &witness, SIGHASH, 0).unwrap();
            let proof = prove();

            std::eprintln!(
                "slab_profile notes={N} layout={layout} packed={} queries={:?} bytes={}",
                key.key.packed_words(),
                key.key.beep_query_counts(),
                proof.as_ref().len(),
            );
            #[cfg(feature = "recovery-fingerprint")]
            {
                let capture = key.key.capture_key();
                std::eprintln!(
                    "slab_domain notes={N} layout={layout} data={} rows={}",
                    capture.data_words,
                    1 << capture.log_rows,
                );
            }

            match operation.as_str() {
                "prove" => {
                    assert!(key.verify(&instance, 0, &proof));
                    for sample in 0..PROVE_SAMPLES {
                        let start = Instant::now();
                        let proof = prove();
                        let elapsed = start.elapsed().as_secs_f64() * 1.0e3;
                        assert!(key.verify(&instance, 0, &proof));
                        std::eprintln!(
                            "slab_prove notes={N} layout={layout} sample={sample} ms={elapsed:.6}"
                        );
                    }
                }
                "verify" => {
                    let verifier = key.into_verifier();
                    for _ in 0..VERIFY_WARMUPS {
                        assert!(verifier.verify(&instance, 0, &proof));
                    }
                    for sample in 0..VERIFY_SAMPLES {
                        let start = Instant::now();
                        assert!(verifier.verify(&instance, 0, &proof));
                        let elapsed = start.elapsed().as_secs_f64() * 1.0e3;
                        std::eprintln!(
                            "slab_verify notes={N} layout={layout} sample={sample} ms={elapsed:.6}"
                        );
                    }
                }
                _ => panic!("expected prove or verify"),
            }
        }

        match env::var("SLAB_BENCH_NOTES").unwrap().as_str() {
            "2" => measure::<2>(),
            "5" => measure::<5>(),
            _ => panic!("expected 2 or 5 payment notes"),
        }
    }

    #[cfg(feature = "benchmark-committed-carries")]
    fn compile_committed_carry_key<const N: usize>() -> BonsaiJoinSplitKey<N> {
        BonsaiJoinSplitKey::compile_with(
            || {
                let circuit = BinaryCircuitBuilder::new()
                    .with_constant_folding()
                    .with_benchmark_committed_carries();
                binary::paths::<N>(circuit, true)
            },
            || None,
            ADDITIONS,
        )
        .unwrap()
    }

    #[cfg(feature = "benchmark-committed-carries")]
    #[test]
    fn committed_carry_payment_proofs_use_their_own_keys() {
        let _guard = keygen_test_guard();
        fn check<const N: usize>(stored: &[u8]) {
            let case = stored::Case::read(stored).expect("stored proof");
            let pinned = BonsaiJoinSplitKey::<N>::new().unwrap().into_verifier();
            let key = compile_committed_carry_key::<N>();
            assert_ne!(key.key.key_digest(), pinned_digest(N));
            let (mut wallet, authorization) = Wallet::with_bonsai_key();
            let witness = wallet.witness();
            let instance = witness.instance(SIGHASH);
            let proof = key.prove(&authorization, &witness, SIGHASH, 0).unwrap();
            let committed = key.into_verifier();
            let stored = Proof::new(case.proof);
            assert!(pinned.verify(&instance, 0, &stored));
            assert!(committed.verify(&instance, 0, &proof));
            assert!(!pinned.verify(&instance, 0, &proof));
            assert!(!committed.verify(&instance, 0, &stored));
        }
        check::<2>(TWO_NOTE_CASE);
        check::<5>(FIVE_NOTE_CASE);
    }

    #[cfg(all(feature = "benchmark-committed-carries", feature = "multicore"))]
    #[test]
    #[ignore = "compares the two payment hash layouts on a single worker"]
    fn benchmark_payment_committed_carries() {
        use std::{hint::black_box, time::Instant};

        fn measure<const N: usize>(committed: bool) {
            const PROOFS: usize = 3;
            const REPEATS: usize = 16;
            assert_eq!(maybe_rayon::current_num_threads(), 1);
            let key = if committed {
                compile_committed_carry_key::<N>()
            } else {
                BonsaiJoinSplitKey::<N>::new().unwrap()
            };
            let capture = key.key.capture_key();
            let [first_queries, second_queries] = key.key.beep_query_counts();
            let (mut wallet, authorization) = Wallet::with_bonsai_key();
            let witness = wallet.witness();
            let instance = witness.instance(SIGHASH);
            let proofs: Vec<_> = (0..PROOFS)
                .map(|_| key.prove(&authorization, &witness, SIGHASH, 0).unwrap())
                .collect();
            for proof in &proofs {
                std::println!(
                    "carry_layout notes={N} committed={committed} packed={} domain={} \
                     queries={first_queries}/{second_queries} bytes={}",
                    capture.data_words,
                    capture.packed_words,
                    proof.as_ref().len(),
                );
            }
            let verifier = key.into_verifier();
            for proof in &proofs {
                assert!(verifier.verify(&instance, 0, proof));
            }
            let mut timings = Vec::with_capacity(PROOFS * REPEATS);
            for proof in (0..REPEATS).flat_map(|_| proofs.iter()) {
                let start = Instant::now();
                let valid = verifier.verify(black_box(&instance), 0, black_box(proof));
                timings.push(start.elapsed().as_nanos());
                assert!(valid);
            }
            for nanos in timings {
                std::println!("carry_verify notes={N} committed={committed} ns={nanos}");
            }
        }

        let committed = match std::env::var("HINOKI_BENCH_CARRY_LAYOUT").as_deref() {
            Ok("committed") => true,
            Ok("temporary") | Err(_) => false,
            Ok(other) => panic!("unsupported carry layout {other}"),
        };
        match std::env::var("HINOKI_BENCH_NOTES").as_deref() {
            Ok("2") => measure::<2>(committed),
            Ok("5") | Err(_) => measure::<5>(committed),
            Ok(other) => panic!("unsupported note count {other}"),
        }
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
                circuit: BonsaiPayment::new(
                    witness.viewing_key(),
                    by_sk,
                    sk,
                    qk,
                    witness.one_time_key(),
                    witness.notes(),
                ),
                preimages: preimages::capture_payment(&witness, by_sk, &sk, &qk).unwrap(),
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
            let mut wallet =
                Wallet::with_viewing_key(wallet.sk, fvk, None, StdRng::seed_from_u64(2));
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
        // The `ask` and `nk` digests and reductions come before the
        // external `rivk`. A digest has 8 words, and a reduction has a
        // quotient of 5 and a remainder of 4.
        const AFTER_SK: usize = preimages::PAYMENT_EXTERNAL_RIVK_CALL;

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
            let mut wallet =
                Wallet::with_viewing_key(wallet.sk, fvk, None, StdRng::seed_from_u64(2));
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
