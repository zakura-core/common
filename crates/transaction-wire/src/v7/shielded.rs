//! Join each shielded effect with its proof and signatures in the authorization map.
use super::sighash;
use crate::{
    ACTION_PROOF_BASE_SIZE, ACTION_PROOF_PER_ACTION_SIZE, ACTION_SIZE, Action, ActionBundle,
    ActionPool, DecodeError, FLAG_CROSS_ADDRESS_ENABLED, FLAGS_ALWAYS_UNSET, Reader,
    SAPLING_OUTPUT_V5_SIZE, SAPLING_SPEND_V5_SIZE, SaplingBundle, SaplingSpend, ZERO_32, ZERO_64,
    ZERO_PROOF, read_output,
};
use zcash_protocol::value::ZatBalance;
fn signature<'a>(r: &mut Reader<'a>) -> Result<&'a [u8; 64], DecodeError> {
    sighash(r)?;
    r.array("signature")
}

pub(super) fn sapling<'a>(
    e: &mut Reader<'a>,
    a: &mut Reader<'a>,
    value_balance: ZatBalance,
) -> Result<SaplingBundle<'a>, DecodeError> {
    let n = e.count("Sapling spends", SAPLING_SPEND_V5_SIZE)?;
    let mut spends = e.elements(n, |r| {
        Ok(SaplingSpend {
            cv: r.array("cv")?,
            nullifier: r.array("nullifier")?,
            rk: r.array("rk")?,
            anchor: &ZERO_32,
            zkproof: &ZERO_PROOF,
            spend_auth_sig: &ZERO_64,
        })
    })?;
    let outputs = e.count("Sapling outputs", SAPLING_OUTPUT_V5_SIZE)?;
    let mut outputs = e.elements(outputs, |r| read_output(r, Some(&ZERO_PROOF)))?;
    if spends.is_empty() && outputs.is_empty() {
        return Err(DecodeError::InvalidV7("empty Sapling bundle"));
    }
    if !spends.is_empty() {
        let anchor = a.array("Sapling anchor")?;
        for spend in &mut spends {
            spend.anchor = anchor;
            spend.zkproof = a.array("spend proof")?;
        }
        for spend in &mut spends {
            spend.spend_auth_sig = signature(a)?;
        }
    }
    for output in &mut outputs {
        output.zkproof = a.array("output proof")?;
    }
    Ok(SaplingBundle {
        spends,
        outputs,
        value_balance,
        binding_sig: signature(a)?,
    })
}
pub(super) fn actions<'a>(
    e: &mut Reader<'a>,
    a: &mut Reader<'a>,
    value_balance: ZatBalance,
    pool: ActionPool,
    has_opaque_payloads: bool,
) -> Result<ActionBundle<'a>, DecodeError> {
    let n = e.count("actions", ACTION_SIZE)?;
    if n == 0 {
        return Err(DecodeError::InvalidV7("empty action bundle"));
    }
    let mut actions = e.elements(n, |r| {
        Ok(Action {
            cv: r.array("cv")?,
            nullifier: r.array("nullifier")?,
            rk: r.array("rk")?,
            cmx: r.array("cmx")?,
            ephemeral_key: r.array("ephemeral key")?,
            enc_ciphertext: r.array("note ciphertext")?,
            out_ciphertext: r.array("outgoing ciphertext")?,
            spend_auth_sig: &ZERO_64,
            opaque_payload: None,
        })
    })?;
    let flags = e.u8("flags")?;
    if flags & FLAGS_ALWAYS_UNSET != 0
        || (pool == ActionPool::Orchard && flags & FLAG_CROSS_ADDRESS_ENABLED != 0)
    {
        return Err(DecodeError::InvalidFlags {
            pool: pool.name(),
            flags,
        });
    }
    if has_opaque_payloads {
        for action in &mut actions {
            action.opaque_payload = Some(e.array("opaque payload")?);
        }
    }
    let anchor = a.array("anchor")?;
    let proof = a.var_bytes("proof")?;
    let expected = n
        .checked_mul(ACTION_PROOF_PER_ACTION_SIZE)
        .and_then(|k| k.checked_add(ACTION_PROOF_BASE_SIZE));
    if expected != Some(proof.len()) {
        return Err(DecodeError::InvalidProofLength {
            pool: pool.name(),
            expected: expected.unwrap_or(usize::MAX),
            actual: proof.len(),
        });
    }
    for action in &mut actions {
        action.spend_auth_sig = signature(a)?
    }
    Ok(ActionBundle {
        pool,
        actions,
        flags,
        value_balance,
        anchor,
        proof,
        binding_sig: signature(a)?,
    })
}
