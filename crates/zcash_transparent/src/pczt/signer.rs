use alloc::vec::Vec;

#[cfg(feature = "transparent-inputs")]
use zcash_script::solver;

use crate::{
    address::{Script, TransparentAddress},
    sighash::{SighashType, SignableInput},
};

impl super::Input {
    /// Helper to prepare a [`SignableInput`] for this input.
    ///
    /// This can be used to calculate the sighash for this input within its transaction,
    /// to produce a signature externally suitable for passing to [`Self::append_signature`].
    pub fn with_signable_input<T, F>(&self, index: usize, f: F) -> T
    where
        F: FnOnce(SignableInput) -> T,
    {
        // For P2PKH, `script_code` is always the same as `script_pubkey`.
        let script_code = self.redeem_script.as_ref().unwrap_or(&self.script_pubkey);

        f(SignableInput {
            hash_type: self.sighash_type,
            index,
            script_code: &Script::from(script_code),
            script_pubkey: &Script::from(&self.script_pubkey),
            value: self.value,
        })
    }

    /// Signs this P2PKH input with a key held elsewhere, such as on a hardware device.
    ///
    /// `pubkey` is the signer's compressed public key and must hash to this input's P2PKH
    /// script. Inputs with a redeem script or a sighash type other than `SIGHASH_ALL` are
    /// refused. `sign` receives the sighash from `calculate_sighash` and returns a
    /// DER-encoded ECDSA signature, which is recorded with the sighash type appended. The
    /// signature is not verified here. Callers verify the finished spends, for example when
    /// extracting the transaction.
    ///
    /// It is the caller's responsibility to perform any semantic validity checks on the
    /// PCZT (for example, confirming that the change amounts are correct) before calling
    /// this method.
    pub fn sign_p2pkh_external<E>(
        &mut self,
        index: usize,
        pubkey: [u8; 33],
        calculate_sighash: impl FnOnce(SignableInput) -> [u8; 32],
        sign: impl FnOnce([u8; 32]) -> Result<Vec<u8>, E>,
    ) -> Result<(), ExternalSignerError<E>> {
        if self.redeem_script.is_some() {
            return Err(ExternalSignerError::RedeemScript);
        }
        if self.sighash_type != SighashType::ALL {
            return Err(ExternalSignerError::UnsupportedSighashType);
        }
        if Script::from(&self.script_pubkey)
            != Script::from(&TransparentAddress::from_pubkey_bytes(&pubkey).script())
        {
            return Err(ExternalSignerError::WrongSpendingKey);
        }
        let sighash = self.with_signable_input(index, calculate_sighash);
        let mut signature = sign(sighash).map_err(ExternalSignerError::Signer)?;
        signature.push(self.sighash_type.encode());
        self.partial_signatures.insert(pubkey, signature);
        Ok(())
    }

    /// Signs the transparent spend with the given spend authorizing key.
    ///
    /// It is the caller's responsibility to perform any semantic validity checks on the
    /// PCZT (for example, comfirming that the change amounts are correct) before calling
    /// this method.
    ///
    /// Returns an error if the spend authorizing key does not match any pubkey involved
    /// with spend control of the input's spent coin. The supported script formats are:
    /// - P2PKH
    /// - P2MS
    /// - P2PK
    #[cfg(feature = "transparent-inputs")]
    pub fn sign<F>(
        &mut self,
        index: usize,
        calculate_sighash: F,
        sk: &secp256k1::SecretKey,
    ) -> Result<(), SignerError>
    where
        F: FnOnce(SignableInput) -> [u8; 32],
    {
        let pubkey = sk.public_key().serialize();
        let p2pkh_addr = TransparentAddress::from_pubkey_bytes(&pubkey);

        // For P2PKH, `script_code` is always the same as `script_pubkey`.
        let script_code = self.redeem_script.as_ref().unwrap_or(&self.script_pubkey);

        // Check that the corresponding pubkey appears in either `script_pubkey` or
        // `redeem_script`.
        match script_code
            .refine()
            .ok()
            .as_ref()
            .and_then(solver::standard)
        {
            Some(solver::ScriptKind::PubKeyHash { hash })
                if TransparentAddress::PublicKeyHash(hash) == p2pkh_addr =>
            {
                Ok(())
            }
            Some(solver::ScriptKind::MultiSig { pubkeys, .. })
                if pubkeys
                    .iter()
                    .any(|data| data.as_slice() == pubkey.as_slice()) =>
            {
                Ok(())
            }
            Some(solver::ScriptKind::PubKey { data }) if data.as_slice() == pubkey.as_slice() => {
                Ok(())
            }
            // This spending key isn't involved with the input in any way we can detect.
            _ => Err(SignerError::WrongSpendingKey),
        }?;

        let sighash = calculate_sighash(SignableInput {
            hash_type: self.sighash_type,
            index,
            script_code: &Script::from(script_code),
            script_pubkey: &Script::from(&self.script_pubkey),
            value: self.value,
        });

        let msg = secp256k1::Message::from_digest(sighash);
        let sig = secp256k1::ecdsa::sign(msg, sk);

        // Signature has to have the SighashType appended to it.
        let mut sig_bytes: Vec<u8> = sig.serialize_der()[..].to_vec();
        sig_bytes.extend([self.sighash_type.encode()]);

        self.partial_signatures.insert(pubkey, sig_bytes);

        Ok(())
    }

    /// Appends the given signature to the transparent spend.
    ///
    /// It is the caller's responsibility to perform any semantic validity checks on the
    /// PCZT (for example, comfirming that the change amounts are correct) before calling
    /// this method.
    ///
    /// Returns an error if the signature does not match any pubkey involved with spend
    /// control of the input's spent coin. The supported script formats are:
    /// - P2PKH
    ///   - The [`Input::hash160_preimages`] field must contan a mapping from the `pubkeyhash` to
    ///     the pubkey.
    /// - P2MS
    /// - P2PK
    ///
    /// [`Input::hash160_preimages`]: super::Input::hash160_preimages
    #[cfg(feature = "transparent-inputs")]
    pub fn append_signature<F>(
        &mut self,
        index: usize,
        calculate_sighash: F,
        sig: secp256k1::ecdsa::Signature,
    ) -> Result<(), SignerError>
    where
        F: FnOnce(SignableInput) -> [u8; 32],
    {
        // For P2PKH, `script_code` is always the same as `script_pubkey`.
        let script_code = self.redeem_script.as_ref().unwrap_or(&self.script_pubkey);
        let script_kind = script_code
            .refine()
            .ok()
            .as_ref()
            .and_then(solver::standard);

        fn to_pubkey(data: &[u8]) -> Result<[u8; 33], SignerError> {
            data.try_into().map_err(|_| SignerError::UnsupportedPubkey)
        }

        // Extract all candidate pubkeys.
        let pubkeys = match script_kind {
            Some(solver::ScriptKind::PubKeyHash { hash }) => {
                let data = self
                    .hash160_preimages()
                    .get(&hash)
                    .ok_or(SignerError::MissingPreimage)?;
                to_pubkey(data).map(|pubkey| vec![pubkey])
            }
            Some(solver::ScriptKind::MultiSig { pubkeys, .. }) => pubkeys
                .iter()
                .map(|data| to_pubkey(data.as_slice()))
                .collect::<Result<Vec<_>, _>>(),
            Some(solver::ScriptKind::PubKey { data }) => {
                to_pubkey(data.as_slice()).map(|pubkey| vec![pubkey])
            }
            // This spending key isn't involved with the input in any way we can detect.
            _ => Err(SignerError::WrongSpendingKey),
        }?;

        let sighash = calculate_sighash(SignableInput {
            hash_type: self.sighash_type,
            index,
            script_code: &Script::from(script_code),
            script_pubkey: &Script::from(&self.script_pubkey),
            value: self.value,
        });
        let msg = secp256k1::Message::from_digest(sighash);

        // Find the pubkey that the signature validates with.
        for pubkey in pubkeys {
            let pk = secp256k1::PublicKey::from_slice(&pubkey)
                .map_err(|_| SignerError::UnsupportedPubkey)?;

            if secp256k1::ecdsa::verify(&sig, msg, &pk).is_ok() {
                // Signature has to have the SighashType appended to it.
                let mut sig_bytes: Vec<u8> = sig.serialize_der()[..].to_vec();
                sig_bytes.extend([self.sighash_type.encode()]);

                self.partial_signatures.insert(pubkey, sig_bytes);

                return Ok(());
            }
        }

        Err(SignerError::InvalidExternalSignature)
    }
}

/// Errors that can occur while signing a transparent input in a PCZT.
#[cfg(feature = "transparent-inputs")]
#[derive(Debug)]
pub enum SignerError {
    /// A provided external signature was not valid for any detected pubkey involved with
    /// spend control of the input's spent coin.
    InvalidExternalSignature,
    /// A required entry in one of the preimage maps is missing.
    MissingPreimage,
    /// A pubkey within the transparent input uses an unsupported format.
    UnsupportedPubkey,
    /// The provided `sk` does not match any pubkey involved with spend control of the
    /// input's spent coin.
    WrongSpendingKey,
}

/// Errors from [`Input::sign_p2pkh_external`].
///
/// [`Input::sign_p2pkh_external`]: super::Input::sign_p2pkh_external
#[derive(Debug, PartialEq, Eq)]
pub enum ExternalSignerError<E> {
    /// The input has a redeem script, so it is not a P2PKH spend.
    RedeemScript,
    /// The input's sighash type is not `SIGHASH_ALL`.
    UnsupportedSighashType,
    /// The public key does not hash to the input's P2PKH script.
    WrongSpendingKey,
    /// The signer callback failed.
    Signer(E),
}

#[cfg(all(test, feature = "transparent-inputs"))]
mod tests {
    use secp256k1::{Message, PublicKey, SecretKey};
    use zcash_protocol::value::Zatoshis;

    use super::ExternalSignerError;
    use crate::{
        address::TransparentAddress,
        builder::TransparentBuilder,
        bundle::{OutPoint, TxOut},
        pczt::Bundle,
    };

    const SIGHASH: [u8; 32] = [7; 32];

    /// Builds a PCZT bundle with one P2PKH input spending a coin of `sk`.
    fn bundle(sk: &SecretKey) -> Bundle {
        let pubkey = PublicKey::from_secret_key(sk);
        let coin = TxOut::new(
            Zatoshis::from_u64(10_000).unwrap(),
            TransparentAddress::from_pubkey(&pubkey).script().into(),
        );
        let mut builder = TransparentBuilder::empty();
        builder
            .add_p2pkh_input(pubkey, OutPoint::new([0; 32], 0), coin)
            .unwrap();
        builder.build_for_pczt().unwrap()
    }

    /// An external signer that holds the coin's key records the same signature as
    /// signing with the key in process.
    #[test]
    fn external_signature_matches_in_process_signing() {
        let sk = SecretKey::from_secret_bytes([1; 32]).unwrap();
        let mut local = bundle(&sk);
        local.inputs_mut()[0].sign(0, |_| SIGHASH, &sk).unwrap();

        let mut external = bundle(&sk);
        external.inputs_mut()[0]
            .sign_p2pkh_external(
                0,
                PublicKey::from_secret_key(&sk).serialize(),
                |_| SIGHASH,
                |sighash| {
                    Ok::<_, ()>(
                        secp256k1::ecdsa::sign(Message::from_digest(sighash), &sk)
                            .serialize_der()
                            .to_vec(),
                    )
                },
            )
            .unwrap();
        assert_eq!(
            external.inputs()[0].partial_signatures,
            local.inputs()[0].partial_signatures
        );
    }

    /// A key that does not control the coin is refused before the signer is called, and
    /// a signer failure records nothing.
    #[test]
    fn external_signer_refuses_other_keys_and_reports_its_own_failure() {
        let sk = SecretKey::from_secret_bytes([1; 32]).unwrap();
        let other = SecretKey::from_secret_bytes([2; 32]).unwrap();
        let mut bundle = bundle(&sk);
        let input = &mut bundle.inputs_mut()[0];

        let result = input.sign_p2pkh_external(
            0,
            PublicKey::from_secret_key(&other).serialize(),
            |_| SIGHASH,
            |_| -> Result<_, ()> { panic!("signed with the wrong key") },
        );
        assert_eq!(result, Err(ExternalSignerError::WrongSpendingKey));

        let result = input.sign_p2pkh_external(
            0,
            PublicKey::from_secret_key(&sk).serialize(),
            |_| SIGHASH,
            |_| Err("device declined"),
        );
        assert_eq!(result, Err(ExternalSignerError::Signer("device declined")));
        assert!(input.partial_signatures.is_empty());
    }
}
