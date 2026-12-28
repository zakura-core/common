//! Take the effects of a transaction from the witnesses that its proofs will use.
use alloc::vec::Vec;
use core::ops::Deref;

use orchard::{
    circuit::{KeySwitchOrchardWitness, ironwood_joinsplit::JoinSplitWitness},
    keys::OutgoingViewingKey,
    note_encryption::JoinSplitOutput,
};
use rand_core::CryptoRng;
use zcash_protocol::value::{ZatBalance, Zatoshis};

use super::{EncryptedJoinSplit, Error, JoinSplit, OrchardSpend};

/// A witness whose outputs [`JoinSplit::encrypt`] has encrypted. It proves like the
/// [`JoinSplitWitness`] it holds, and `encrypt` does not take it, so its notes get one memo
/// each.
///
/// Encrypting once and going on to the proof inputs compiles:
///
/// ```
/// use orchard::circuit::ironwood_joinsplit::{JoinSplitInstance, JoinSplitWitness};
/// use rand_core::CryptoRng;
/// use zcash_primitives::transaction::v7::ironwood_joinsplit::JoinSplit;
///
/// fn once(witness: JoinSplitWitness<2>, rng: &mut impl CryptoRng) -> JoinSplitInstance<2> {
///     let (_, witness) = JoinSplit::encrypt(witness, [(None, [0; 512]); 2], rng).unwrap();
///     witness.instance([0; 32])
/// }
/// ```
///
/// Encrypting the same witness again does not:
///
/// ```compile_fail
/// use orchard::circuit::ironwood_joinsplit::JoinSplitWitness;
/// use rand_core::CryptoRng;
/// use zcash_primitives::transaction::v7::ironwood_joinsplit::JoinSplit;
///
/// fn twice(witness: JoinSplitWitness<2>, rng: &mut impl CryptoRng) {
///     let (_, witness) = JoinSplit::encrypt(witness, [(None, [0; 512]); 2], rng).unwrap();
///     let _ = JoinSplit::encrypt(witness, [(None, [1; 512]); 2], rng);
/// }
/// ```
#[derive(Debug)]
pub struct EncryptedWitness<const N: usize, const M: usize = N>(JoinSplitWitness<N, M>);

impl<const N: usize, const M: usize> Deref for EncryptedWitness<N, M> {
    type Target = JoinSplitWitness<N, M>;

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl JoinSplit {
    /// Encrypts the outputs of `witness` in order, each with a memo and the key that can
    /// recover it, if any. Pass the encrypted JoinSplit to [`Effects::new`](super::Effects::new)
    /// and use the returned witness for its proof.
    ///
    /// Another memo for the same note would reuse its encryption key and nonce. This takes
    /// the witness and returns it as an [`EncryptedWitness`], which cannot be encrypted
    /// again, and drops it on error. It is still up to the caller to make each witness with
    /// fresh randomness, as [`JoinSplitOutput::encrypt`] requires, and not to encrypt the
    /// notes of [`JoinSplitWitness::output_notes`] in any other way.
    pub fn encrypt<const N: usize, const M: usize>(
        witness: JoinSplitWitness<N, M>,
        outputs: [(Option<&OutgoingViewingKey>, [u8; 512]); M],
        rng: &mut impl CryptoRng,
    ) -> Result<(EncryptedJoinSplit, EncryptedWitness<N, M>), Error> {
        let mut ciphertexts = Vec::with_capacity(M);
        let mut payloads = Vec::with_capacity(M);
        for (note, (ovk, memo)) in witness.output_notes().iter().zip(outputs) {
            let (output, payload) =
                JoinSplitOutput::encrypt(ovk, *note, memo, rng).map_err(Error::Encryption)?;
            ciphertexts.push(output);
            payloads.push(payload);
        }
        let joinsplit = Self {
            nullifiers: witness.nullifiers().to_vec(),
            value_balance: ZatBalance::from_i64(witness.value_balance())
                .map_err(|_| Error::Balance)?,
            outputs: ciphertexts,
        };
        Ok((
            EncryptedJoinSplit::new(joinsplit, payloads)?,
            EncryptedWitness(witness),
        ))
    }
}

impl OrchardSpend {
    /// What the proof of `witness` spends.
    pub fn new(witness: &KeySwitchOrchardWitness) -> Result<Self, Error> {
        Ok(Self {
            nullifiers: witness.nullifiers(),
            value_balance: Zatoshis::from_nonnegative_i64(witness.value_balance())
                .map_err(|_| Error::Balance)?,
        })
    }
}
