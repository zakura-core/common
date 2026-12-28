//! Take the effects of a transaction from the witnesses that its proofs will use.
use alloc::vec::Vec;

use orchard::{
    bundle::opaque_payloads::OpaquePayload,
    circuit::{KeySwitchOrchardWitness, ironwood_joinsplit::JoinSplitWitness},
    keys::OutgoingViewingKey,
    note_encryption::JoinSplitOutput,
};
use rand_core::CryptoRng;
use zcash_protocol::value::{ZatBalance, Zatoshis};

use super::{Error, JoinSplit, OrchardSpend};

impl JoinSplit {
    /// Encrypts the outputs of `witness` in order, each with a memo and the key that can
    /// recover it, if any. Also returns their payloads, for
    /// [`Effects::new`](super::Effects::new).
    ///
    /// Do this once for each witness. Another memo for the same note would reuse its
    /// encryption key and nonce.
    pub fn encrypt<const N: usize, const M: usize>(
        witness: &JoinSplitWitness<N, M>,
        outputs: [(Option<&OutgoingViewingKey>, [u8; 512]); M],
        rng: &mut impl CryptoRng,
    ) -> Result<(Self, Vec<OpaquePayload>), Error> {
        let (outputs, payloads) = (witness.output_notes().iter())
            .zip(outputs)
            .map(|(note, (ovk, memo))| {
                JoinSplitOutput::encrypt(ovk, *note, memo, rng)
                    .expect("the outputs of a JoinSplit are Ironwood notes")
            })
            .unzip();
        let joinsplit = Self {
            nullifiers: witness.nullifiers().to_vec(),
            value_balance: ZatBalance::from_i64(witness.value_balance())
                .map_err(|_| Error::Balance)?,
            outputs,
        };
        Ok((joinsplit, payloads))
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
