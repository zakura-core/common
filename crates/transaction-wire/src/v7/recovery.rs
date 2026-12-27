//! Borrowed view of the experimental standalone recovery JoinSplit.
use super::{DecodeError, Reader};
use alloc::vec::Vec;

/// A spent nullifier paired with an output in commitment tree order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecoveryPair<'a> {
    /// Also the rho for this output.
    pub nullifier: &'a [u8; 32],
    /// Extracted commitment.
    pub cmx: &'a [u8; 32],
    /// Ephemeral public key.
    pub ephemeral_key: &'a [u8; 32],
    /// Encrypted note.
    pub enc_ciphertext: &'a [u8; 580],
    /// Outgoing ciphertext.
    pub out_ciphertext: &'a [u8; 80],
    /// Fixed opaque payload.
    pub payload: &'a [u8; crate::OPAQUE_PAYLOAD_LEN],
}

/// Structural view only. The proof and root have not been verified.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecoveryBundle<'a> {
    /// Recovery tree root.
    pub anchor: &'a [u8; 32],
    /// Includes every padding pair.
    pub pairs: Vec<RecoveryPair<'a>>,
    /// Encoded authorization.
    pub proof: &'a [u8],
}

pub(super) fn read<'a>(
    e: &mut Reader<'a>,
    a: &mut Reader<'a>,
) -> Result<RecoveryBundle<'a>, DecodeError> {
    let count = e.u8("pair count")?;
    if !matches!(count, 2 | 5) || a.remaining() == 0 {
        return Err(DecodeError::InvalidV7(
            "invalid recovery shape or missing proof",
        ));
    }
    let anchor = e.array("recovery root")?;
    let mut pairs: Vec<RecoveryPair<'a>> = Vec::with_capacity(count.into());
    for _ in 0..count {
        let nullifier = e.array("nullifier")?;
        if pairs.iter().any(|p| p.nullifier == nullifier) {
            return Err(DecodeError::InvalidV7("repeated recovery nullifier"));
        }
        pairs.push(RecoveryPair {
            nullifier,
            cmx: e.array("cmx")?,
            ephemeral_key: e.array("ephemeral key")?,
            enc_ciphertext: e.array("note ciphertext")?,
            out_ciphertext: e.array("outgoing ciphertext")?,
            payload: e.array("opaque payload")?,
        });
    }
    Ok(RecoveryBundle {
        anchor,
        pairs,
        proof: a.take(a.remaining(), "proof")?,
    })
}
