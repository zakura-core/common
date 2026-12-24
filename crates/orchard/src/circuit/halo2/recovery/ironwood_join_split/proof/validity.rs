//! The compiled key switch validity statement and its proofs.

use alloc::{string::String, vec, vec::Vec};
use core::fmt;

use crate::backend::halo2_gadgets::utilities::hinoki::blake2b::DIGEST_WORDS;
use crate::backend::halo2_proofs::plonk::{Circuit, ConstraintSystem};
use hinoki::{BinaryCircuitBuilder, HinokiKey, HinokiProof, InstanceShape, InstanceValue};

use super::{
    super::{
        Fp, Instance, JoinSplitWitness, SIGHASH_BYTES, key_switch_validity::KeySwitchValidity,
        row_log,
    },
    PRF_WORD_BUDGET, PROFILE, binary, distinct_nullifiers, instance_columns, instance_refs,
    layout::Layout,
    paths, preimages,
};
use crate::{
    Proof,
    hardware_wallet::{
        KeyCommitment, KeyCommitmentExtra, KeyCommitmentTrapdoor, commitment_preimage,
    },
    recovery::key_switch::{
        authorization::{KeySwitchAuthKey, KeySwitchAuthProof},
        statement::commitment_words,
    },
};

/// Separates this statement's transcripts from the JoinSplit's and the key switch
/// authorization's. Not assigned yet.
const TRANSCRIPT_DOMAIN: &[u8] = b"zcash/ironwood-key-switch-validity/native-pallas/v1";

/// Pins what [`super::pinned_digest`] pins, for the validity statement.
const fn pinned_digest(notes: usize) -> &'static [u8] {
    match notes {
        2 => include_bytes!(
            "../../../../../circuit_data/circuit_description_ironwood_key_switch_validity"
        ),
        5 => include_bytes!(
            "../../../../../circuit_data/circuit_description_ironwood_key_switch_validity_5"
        ),
        _ => panic!("a JoinSplit has 2 or 5 inputs and outputs"),
    }
}

/// The compiled key switch validity statement for a JoinSplit with `N` inputs and `N`
/// outputs, shared by provers and verifiers. `N` is 2 or 5. Another size fails to
/// compile.
///
/// It proves an IronwoodJoinSplit whose inputs are under the keys that a
/// [`KeyCommitment`] commits to, without the spending key.
///
/// Experimental: the commitment's domain byte and the transcript domain are
/// placeholders until assigned, and Hinoki's complete soundness and zero-knowledge
/// analyses are still open.
pub struct KeySwitchValidityKey<const N: usize> {
    key: HinokiKey,
    recipe: binary::Recipe,
}

impl<const N: usize> fmt::Debug for KeySwitchValidityKey<N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("KeySwitchValidityKey")
            .finish_non_exhaustive()
    }
}

impl<const N: usize> KeySwitchValidityKey<N> {
    /// Compiles the statement and checks it against the pinned key digest of its size,
    /// so a prover and a verifier agree on the relation and its opening profile.
    pub fn new() -> Result<Self, String> {
        let key = Self::compile()?;
        if key.key.key_digest() != pinned_digest(N) {
            return Err("compiled key switch validity key differs from the pinned digest".into());
        }
        Ok(key)
    }

    /// Compiles the statement without checking the pinned digest.
    fn compile() -> Result<Self, String> {
        let circuit = KeySwitchValidity::<N>::unknown();
        let config = KeySwitchValidity::<N>::configure(&mut ConstraintSystem::default());
        let lengths = preimages::validity_lengths(N);
        let layout = Layout::discover(&circuit, &config.join_split, Some(&lengths))?;
        let (binary, recipe) = binary::compile(
            BinaryCircuitBuilder::new().with_constant_folding(),
            layout.leaves,
            layout.roots,
            &layout.hashes,
            PRF_WORD_BUDGET,
            None,
        )?;
        let mut columns = instance_columns(N);
        columns.push(vec![InstanceValue::Unsigned(u64::BITS as u8); DIGEST_WORDS]);
        let key = HinokiKey::from_circuit_with_separated_binary(
            const { row_log(N) },
            &circuit,
            TRANSCRIPT_DOMAIN,
            InstanceShape::new(columns),
            binary,
            PROFILE,
        )?;
        Ok(Self { key, recipe })
    }

    /// Proves the JoinSplit of `witness` in a transaction with digest `sighash`, and
    /// that its viewing key and `extra` open `KeyCommitment::derive(fvk, extra, trapdoor)`.
    pub fn prove(
        &self,
        witness: &JoinSplitWitness<N>,
        extra: &KeyCommitmentExtra,
        trapdoor: &KeyCommitmentTrapdoor,
        sighash: [u8; SIGHASH_BYTES],
    ) -> Result<Proof, String> {
        let fvk = witness.viewing_key();
        self.prove_circuit(
            &KeySwitchValidity::new(fvk, extra, trapdoor, witness.notes()),
            &preimages::capture_validity(witness, commitment_preimage(fvk, extra, trapdoor))?,
            &columns(
                &witness.instance(sighash),
                &KeyCommitment::derive(fvk, extra, trapdoor),
            ),
        )
        .map(|proof| Proof::new(proof.to_bytes()))
    }

    /// Returns whether both proofs of a key switch hold for one `commitment` and the
    /// digest of one transaction: `authorization`, that the hardware wallet knows the
    /// spending key behind `commitment` and approved the transaction, and `validity`,
    /// that `instance` spends notes under the same keys. It rejects an instance that
    /// repeats a nullifier.
    ///
    /// It takes both because `validity` alone authorizes nothing: anyone with the viewing
    /// keys can make it.
    ///
    /// The caller must check that the anchor is a root of the tree, that the digest is the
    /// transaction's and covers `commitment`, and that no nullifier repeats across the
    /// transaction or the chain.
    pub fn verify(
        &self,
        authorization_key: &KeySwitchAuthKey,
        instance: &Instance<N>,
        commitment: &KeyCommitment,
        authorization: &KeySwitchAuthProof,
        validity: &Proof,
    ) -> bool {
        self.verify_validity(instance, commitment, validity)
            && authorization_key.verify(commitment, &instance.sighash, authorization)
    }

    /// Returns whether `validity` alone holds, which doesn't authorize the key switch.
    fn verify_validity(
        &self,
        instance: &Instance<N>,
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
        circuit: &KeySwitchValidity<N>,
        preimages: &[Vec<u8>],
        columns: &[Vec<Fp>],
    ) -> Result<HinokiProof, String> {
        let instances = instance_refs(columns);
        if !self.accepts(&instances) {
            return Err("invalid key switch validity public inputs".into());
        }
        let inputs = self
            .recipe
            .witness_inputs(&paths(&circuit.inputs)?, preimages, &[])?;
        self.key
            .prove_circuit_with_binary(circuit, &instances, &inputs)
    }

    fn accepts(&self, instances: &[&[Fp]]) -> bool {
        distinct_nullifiers::<N>(instances) && self.key.accepts_instance(instances)
    }
}

/// The public columns: the JoinSplit's, then the commitment's words.
fn columns<const N: usize>(instance: &Instance<N>, commitment: &KeyCommitment) -> Vec<Vec<Fp>> {
    let mut columns = instance.to_halo2_instance();
    columns.push(commitment_words(commitment));
    columns
}

#[cfg(test)]
mod tests {
    use std::fs;

    use super::{
        super::super::{NULLIFIER_ROW, PRIMARY_COLUMN, SIGHASH_COLUMN, Scalar},
        *,
    };
    #[cfg(feature = "test-rigidity")]
    use crate::backend::halo2_gadgets::utilities::hinoki::rigidity::{self, Lie};
    use crate::{
        backend::{
            ff::{Field, PrimeField},
            halo2_proofs::{
                circuit::Value,
                dev::{FailureLocation, MockProver, VerifyFailure},
                plonk::Any,
            },
        },
        hardware_wallet::{KEY_COMMITMENT_EXTRA_BYTES, TrapdoorSecret},
        keys::{FullViewingKey, SpendingKey},
        note::{Nullifier, PRF_EXPAND_PERSONALIZATION},
        recovery::ironwood_join_split::tests::wallet::{SIGHASH, Wallet},
        value::ValueSum,
    };

    /// Where `ak` starts in the hash input of `C`, after the trapdoor and the domain byte.
    const AK_BYTE: usize = 33;
    const EXTRA: [u8; KEY_COMMITMENT_EXTRA_BYTES] = [0x33; KEY_COMMITMENT_EXTRA_BYTES];

    /// A Bonsai public key, for these tests any 36 bytes, and the trapdoor that
    /// the device derives.
    fn opening(sk: &SpendingKey) -> (KeyCommitmentExtra, KeyCommitmentTrapdoor) {
        let extra = KeyCommitmentExtra::from_bytes(EXTRA);
        let trapdoor = TrapdoorSecret::from_spending_key(sk).trapdoor(&extra);
        (extra, trapdoor)
    }

    /// Set `ORCHARD_CIRCUIT_TEST_GENERATE_NEW_PROOF` to write new digests.
    #[test]
    fn keys_match_the_pinned_digests() {
        let digests = [
            KeySwitchValidityKey::<2>::compile()
                .unwrap()
                .key
                .key_digest(),
            KeySwitchValidityKey::<5>::compile()
                .unwrap()
                .key
                .key_digest(),
        ];
        if std::env::var_os("ORCHARD_CIRCUIT_TEST_GENERATE_NEW_PROOF").is_some() {
            let path = "src/circuit_data/circuit_description_ironwood_key_switch_validity";
            for (digest, suffix) in digests.iter().zip(["", "_5"]) {
                fs::write(alloc::format!("{path}{suffix}"), digest).expect("write the key digest");
            }
            return;
        }
        assert_eq!(digests[0], pinned_digest(2));
        assert_eq!(digests[1], pinned_digest(5));
    }

    /// Prove a key switch of `N` notes and check that the proof holds for its public
    /// inputs only.
    fn binds_every_public_input<const N: usize>() {
        let mut wallet = Wallet::new();
        let witness = wallet.witness::<N>();
        let (extra, trapdoor) = opening(&wallet.sk);
        let commitment = KeyCommitment::derive(&wallet.fvk, &extra, &trapdoor);
        let key = KeySwitchValidityKey::<N>::new().unwrap();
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
        let other = wallet.witness::<N>().instance(SIGHASH);
        let other_nullifiers = [(); N].map(|()| Nullifier::dummy(&mut wallet.rng));
        let mut changes = vec![witness.instance([0; SIGHASH_BYTES])];
        let mut change = |edit: &dyn Fn(&mut Instance<N>)| {
            let mut changed = instance.clone();
            edit(&mut changed);
            changes.push(changed);
        };
        change(&|changed| changed.anchor.root[0] ^= 1);
        change(&|changed| changed.value_balance = ValueSum::zero());
        change(&|changed| changed.nullifiers.swap(0, N - 1));
        for (index, nullifier) in other_nullifiers.into_iter().enumerate() {
            change(&|changed| changed.nullifiers[index] = nullifier);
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
        // The bare relation lets one note fill both inputs. Only the checks around it
        // refuse that, when proving and when verifying.
        let mut wallet = Wallet::new();
        let witness = wallet.spend([wallet.input(0), wallet.input(0)], 1).unwrap();
        let (extra, trapdoor) = opening(&wallet.sk);
        let key = KeySwitchValidityKey::<2>::new().unwrap();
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

    #[test]
    fn proofs_bind_every_public_input() {
        binds_every_public_input::<2>();
        binds_every_public_input::<5>();
    }

    #[test]
    fn a_key_switch_needs_both_proofs_over_one_commitment_and_transaction() {
        let mut wallet = Wallet::new();
        let witness = wallet.witness::<2>();
        let (extra, trapdoor) = opening(&wallet.sk);
        let commitment = KeyCommitment::derive(&wallet.fvk, &extra, &trapdoor);
        let instance = witness.instance(SIGHASH);
        let authorization_key = KeySwitchAuthKey::new().unwrap();
        let key = KeySwitchValidityKey::new().unwrap();
        let authorize =
            |sk: &SpendingKey, extra: [u8; KEY_COMMITMENT_EXTRA_BYTES], message: [u8; 32]| {
                let extra = KeyCommitmentExtra::from_bytes(extra);
                authorization_key
                    .prove(sk, &extra, &trapdoor, &message)
                    .unwrap()
            };
        let validity = key.prove(&witness, &extra, &trapdoor, SIGHASH).unwrap();
        let accepts = |authorization: &KeySwitchAuthProof| {
            key.verify(
                &authorization_key,
                &instance,
                &commitment,
                authorization,
                &validity,
            )
        };
        assert!(accepts(&authorize(&wallet.sk, EXTRA, SIGHASH)));

        // An authorization of another transaction, another commitment of this wallet or
        // another wallet doesn't authorize this one, and neither does the validity proof.
        let other = SpendingKey::from_bytes([7; 32]).unwrap();
        assert!(!accepts(&authorize(&wallet.sk, EXTRA, [0; 32])));
        assert!(!accepts(&authorize(
            &wallet.sk,
            [0; KEY_COMMITMENT_EXTRA_BYTES],
            SIGHASH
        )));
        assert!(!accepts(&authorize(&other, EXTRA, SIGHASH)));
        assert!(!accepts(&KeySwitchAuthProof::from_bytes(
            validity.as_ref().to_vec()
        )));
        // A valid authorization doesn't cover a changed transaction.
        let mut changed = instance.clone();
        changed.value_balance = ValueSum::zero();
        assert!(!key.verify(
            &authorization_key,
            &changed,
            &commitment,
            &authorize(&wallet.sk, EXTRA, SIGHASH),
            &validity
        ));
    }

    /// The circuit and hash inputs of a key switch, and its public inputs.
    struct Honest<const N: usize> {
        circuit: KeySwitchValidity<N>,
        preimages: Vec<Vec<u8>>,
        instance: Instance<N>,
        commitment: KeyCommitment,
    }

    impl<const N: usize> Honest<N> {
        fn new() -> Self {
            let mut wallet = Wallet::new();
            let witness = wallet.witness();
            Self::spending(&wallet, &witness)
        }

        fn spending(wallet: &Wallet, witness: &JoinSplitWitness<N>) -> Self {
            let (extra, trapdoor) = opening(&wallet.sk);
            let preimage = commitment_preimage(&wallet.fvk, &extra, &trapdoor);
            Self {
                circuit: KeySwitchValidity::new(&wallet.fvk, &extra, &trapdoor, witness.notes()),
                preimages: preimages::capture_validity(witness, preimage).unwrap(),
                instance: witness.instance(SIGHASH),
                commitment: KeyCommitment::derive(&wallet.fvk, &extra, &trapdoor),
            }
        }

        fn mock(&self) -> MockProver<Fp> {
            let columns = columns(&self.instance, &self.commitment);
            MockProver::run(row_log(N), &self.circuit, columns).unwrap()
        }
    }

    #[test]
    fn rejects_keys_that_do_not_open_the_commitment() {
        let honest = Honest::<2>::new();
        honest.mock().assert_satisfied();

        // Another wallet's commitment, another `extra` and another trapdoor.
        let mut changed = Honest::<2>::new();
        let other = FullViewingKey::from(&SpendingKey::from_bytes([7; 32]).unwrap());
        let (extra, trapdoor) = opening(&SpendingKey::from_bytes([7; 32]).unwrap());
        changed.commitment = KeyCommitment::derive(&other, &extra, &trapdoor);
        assert!(changed.mock().verify().is_err());
        let mut changed = Honest::<2>::new();
        changed.circuit.extra = Value::known([0; KEY_COMMITMENT_EXTRA_BYTES]);
        assert!(changed.mock().verify().is_err());
        let mut changed = Honest::<2>::new();
        changed.circuit.trapdoor = Value::known([0; 32]);
        assert!(changed.mock().verify().is_err());

        // A commitment that does open to other keys, which don't own the inputs.
        let mut changed = Honest::<2>::new();
        let keys = other.to_bytes();
        let (keys, _) = keys.as_chunks::<32>();
        changed.circuit.keys = Value::known([keys[0], keys[1], keys[2]]);
        let (extra, trapdoor) = opening(&Wallet::new().sk);
        changed.commitment = KeyCommitment::derive(&other, &extra, &trapdoor);
        assert!(changed.mock().verify().is_err());
    }

    #[test]
    fn rejects_each_changed_public_value() {
        binds_each_public_copy::<2>();
        binds_each_public_copy::<5>();
    }

    /// A changed nullifier, output commitment, balance or word of `C` breaks the copy that
    /// ties it to the circuit.
    fn binds_each_public_copy<const N: usize>() {
        let honest = Honest::<N>::new();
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
        assert_eq!(changed.len(), N + N + 1 + DIGEST_WORDS);
        let failures = MockProver::run(row_log(N), &honest.circuit, columns)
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
        // `rivk_ext + r_P` fits in 32 bytes and gives the same viewing keys, so only the
        // range check of `rivk_ext` can reject a commitment to those bytes.
        let mut changed = Honest::<2>::new();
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
        let dummy = JoinSplitWitness::<2>::dummy_input(&wallet.fvk, &mut wallet.rng);
        let inputs = [wallet.input(0), dummy];
        let witness = wallet.spend(inputs, 1).unwrap();
        let mut changed = Honest::spending(&wallet, &witness);
        changed.mock().assert_satisfied();

        let preimage = changed.preimages.last_mut().unwrap();
        let (keys, _) = preimage[AK_BYTE..].as_chunks_mut::<32>();
        keys[0][31] |= 0x80;
        changed.circuit.keys = Value::known([keys[0], keys[1], keys[2]]);
        changed.commitment = hash(preimage);
        assert!(changed.mock().verify().is_err());
    }

    #[cfg(feature = "test-rigidity")]
    #[test]
    fn rejects_a_commitment_that_the_binary_trace_does_not_compute() {
        let honest = Honest::<2>::new();
        let key = KeySwitchValidityKey::<2>::new().unwrap();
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
            MockProver::run(row_log(2), &honest.circuit, columns.clone()).unwrap()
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
