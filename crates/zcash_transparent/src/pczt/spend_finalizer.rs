use zcash_script::{pattern::push_script, pv, script, solver};

use crate::address::TransparentAddress;

impl super::Bundle {
    /// Finalizes P2PKH and P2SH multisig spends using the signature digests of the
    /// enclosing transaction. The callback must use the supplied input and hash type,
    /// returning `None` if its digest cannot be computed.
    ///
    /// Every partial must declare the input's hash type. Only signatures that verify
    /// count toward a multisig threshold. An error leaves the bundle untouched.
    pub fn finalize_spends(
        &mut self,
        mut sighash: impl FnMut(crate::sighash::SignableInput<'_>) -> Option<[u8; 32]>,
    ) -> Result<(), SpendFinalizerError> {
        let mut scripts = alloc::vec::Vec::with_capacity(self.inputs.len());
        for (index, input) in self.inputs.iter().enumerate() {
            let raw_der =
                self.signature_encoding == crate::builder::EcdsaSignatureEncoding::V7Variant0;
            if (raw_der && input.sighash_type != crate::sighash::SighashType::ALL)
                || input
                    .partial_signatures
                    .values()
                    .any(|sig| sig.last() != Some(&input.sighash_type.encode()))
            {
                return Err(SpendFinalizerError::InvalidSignature);
            }
            let digest = input
                .with_signable_input(index, &mut sighash)
                .ok_or(SpendFinalizerError::MissingSignatureDigest)?;
            let signature_push = |pubkey: &[u8; 33], partial: &[u8]| {
                use zcash_script::signature::{Decoded, Validity};
                let Validity::Valid(signature) = Decoded::from_bytes(partial, false, false) else {
                    return None;
                };
                if !signature.verify(&digest, pubkey) {
                    return None;
                }
                let bytes = if raw_der {
                    partial.split_last()?.1
                } else {
                    partial
                };
                pv::push_value(bytes)
            };
            let script = TransparentAddress::from_script_from_chain(&input.script_pubkey)
                .ok_or(SpendFinalizerError::UnsupportedScriptPubkey)
                .and_then(|address| match address {
                    TransparentAddress::PublicKeyHash(hash) => {
                        let mut iter = input.partial_signatures.iter();
                        match (iter.next(), iter.next()) {
                            (Some(entry), None) => Ok(entry),
                            (None, _) => Err(SpendFinalizerError::MissingSignature),
                            (Some(_), Some(_)) => Err(SpendFinalizerError::UnexpectedSignatures),
                        }
                        .and_then(|(pubkey, sig_bytes)| {
                            // Check that the signature is for this input.
                            if hash[..] != crate::util::hash160::hash(pubkey)[..] {
                                Err(SpendFinalizerError::UnexpectedSignatures)
                            } else {
                                // P2PKH scriptSig
                                Ok(script::Component(vec![
                                    signature_push(pubkey, sig_bytes)
                                        .ok_or(SpendFinalizerError::InvalidSignature)?,
                                    // `pubkey` is a fixed 33-byte compressed key, so its push always fits.
                                    pv::push_value(pubkey).expect("33-byte pubkey fits"),
                                ]))
                            }
                        })
                    }
                    TransparentAddress::ScriptHash(_) => {
                        let redeem_script = input
                            .redeem_script
                            .as_ref()
                            .ok_or(SpendFinalizerError::MissingRedeemScript)?
                            .refine()
                            .map_err(|_| SpendFinalizerError::UnsupportedRedeemScript)?;

                        match solver::standard(&redeem_script) {
                            Some(solver::ScriptKind::MultiSig { required, pubkeys }) => {
                                // P2MS-in-P2SH `script_sig` format is:
                                // - Dummy OP_0 to bypass OP_CHECKMULTISIG bug.
                                let mut script_sig = vec![pv::_0];

                                // - PushData(signature) * required
                                //
                                // The OP_CHECKMULTISIG logic matches pubkeys and
                                // signatures together sequentially, so we look for
                                // signatures in the order that the pubkeys exist in
                                // `redeem_script`.
                                let mut signatures_found = 0;
                                let mut skipped_uncompressed = false;
                                for pubkey in pubkeys {
                                    // Once we reach the threshold of required signatures,
                                    // any additional signatures present in the PCZT are
                                    // discarded.
                                    if signatures_found == required {
                                        break;
                                    }

                                    // PCZT only carries signatures for compressed pubkeys,
                                    // so the other keys in the script can still meet the
                                    // threshold.
                                    let Ok(pubkey) = <[u8; 33]>::try_from(pubkey.as_slice()) else {
                                        skipped_uncompressed = true;
                                        continue;
                                    };

                                    // If we have a signature from this pubkey, use it.
                                    if let Some(sig) = input
                                        .partial_signatures
                                        .get(&pubkey)
                                        .and_then(|s| signature_push(&pubkey, s))
                                    {
                                        // Valid signatures always fit into `PushData`s.
                                        script_sig.push(sig);
                                        signatures_found += 1;
                                    }
                                }
                                if signatures_found < required {
                                    return Err(if skipped_uncompressed {
                                        SpendFinalizerError::UncompressedPubkeyInScript
                                    } else {
                                        SpendFinalizerError::MissingSignature
                                    });
                                }

                                // - PushData(redeem_script)
                                script_sig.push(
                                    push_script(&redeem_script)
                                        .ok_or(SpendFinalizerError::RedeemScriptTooLong)?,
                                );

                                // P2SH scriptSig
                                Ok(script::Component(script_sig))
                            }
                            _ => Err(SpendFinalizerError::UnsupportedScriptPubkey),
                        }
                    }
                })?;
            scripts.push(script);
        }

        // All other data except the UTXO and proprietary fields in the input should be
        // cleared from the PSBT. The UTXO should be kept to allow Transaction Extractors
        // to verify the final network serialized transaction.
        for (input, script) in self.inputs.iter_mut().zip(scripts) {
            input.script_sig = Some(script);
            input.required_time_lock_time = None;
            input.required_height_lock_time = None;
            input.redeem_script = None;
            input.partial_signatures.clear();
            input.bip32_derivation.clear();
            input.ripemd160_preimages.clear();
            input.sha256_preimages.clear();
            input.hash160_preimages.clear();
            input.hash256_preimages.clear();
        }

        Ok(())
    }
}

/// Errors that can occur while finalizing the transparent inputs of a PCZT bundle.
#[derive(Debug)]
pub enum SpendFinalizerError {
    /// `script_pubkey` is a P2SH script, but `redeem_script` is not set.
    MissingRedeemScript,
    /// `script_pubkey` is a P2SH script, but `redeem_script` is too long for a `PushData`.
    RedeemScriptTooLong,
    /// `partial_signatures` contained too few signatures.
    MissingSignature,
    /// The transaction digest for an input could not be computed.
    MissingSignatureDigest,
    /// `partial_signatures` contained an invalid signature.
    InvalidSignature,
    /// `redeem_script` contained an uncompressed pubkey, which PCZT cannot carry a
    /// signature for, and the signatures for its compressed pubkeys did not meet the
    /// threshold.
    UncompressedPubkeyInScript,
    /// `partial_signatures` contained unexpected signatures.
    UnexpectedSignatures,
    /// The `script_pubkey` kind is unsupported.
    UnsupportedScriptPubkey,
    /// The `redeem_script` kind is unsupported.
    UnsupportedRedeemScript,
}

#[cfg(all(test, feature = "std", feature = "transparent-inputs"))]
mod tests {
    use alloc::vec::Vec;
    use secp256k1::SecretKey;
    use zcash_protocol::value::Zatoshis;
    use zcash_script::{
        interpreter::{CallbackTransactionSignatureChecker, Flags},
        pattern::check_multisig,
        script::{Component, Evaluable, FromChain, Raw},
    };

    use super::SpendFinalizerError;
    use crate::builder::EcdsaSignatureEncoding;
    use crate::{
        address::TransparentAddress,
        builder::TransparentBuilder,
        bundle::{OutPoint, TxOut},
    };

    /// Finalizes a 2-of-3 multisig spend whose first key is uncompressed, signed by the
    /// keys at `signers` (indices into the three keys).
    fn finalize(
        signers: &[usize],
        encoding: EcdsaSignatureEncoding,
    ) -> Result<bool, SpendFinalizerError> {
        let sks = [1u8, 2, 3].map(|i| SecretKey::from_secret_bytes([i; 32]).unwrap());
        let pk = |i: usize| secp256k1::PublicKey::from_secret_key(&sks[i]);
        let uncompressed = pk(0).serialize_uncompressed();
        let compressed = [pk(1).serialize(), pk(2).serialize()];
        let redeem_script: FromChain = Component(
            check_multisig(
                2,
                &[&uncompressed[..], &compressed[0], &compressed[1]],
                false,
            )
            .unwrap(),
        )
        .weaken();
        let taddr =
            TransparentAddress::ScriptHash(crate::util::hash160::hash(&redeem_script.to_bytes()));
        let coin = TxOut::new(Zatoshis::from_u64(10000).unwrap(), taddr.script().into());

        let mut builder = TransparentBuilder::empty().with_signature_encoding(encoding);
        builder
            .add_p2sh_input(redeem_script, OutPoint::new([0u8; 32], 0), coin.clone())
            .unwrap();
        let mut bundle = builder.build_for_pczt().unwrap();
        for &i in signers {
            // PCZT signs only with compressed keys, so key 0 cannot add a signature.
            let _ = bundle.inputs_mut()[0].sign(0, |_| [0u8; 32], &sks[i]);
        }
        let mut bundle = super::super::Bundle::parse_with_signature_encoding(
            bundle.inputs,
            bundle.outputs,
            encoding,
        )
        .unwrap();
        bundle.finalize_spends(|_| Some([0; 32]))?;

        let checker = CallbackTransactionSignatureChecker {
            sighash: &|_, _| Some([0u8; 32]),
            lock_time: 0,
            is_final: true,
        };
        let script_sig = bundle.inputs[0].script_sig.as_ref().unwrap().to_bytes();
        Ok(
            Raw::from_raw_parts(script_sig, coin.script_pubkey().0.0.clone())
                .eval(
                    Flags::P2SH
                        | Flags::CHECKLOCKTIMEVERIFY
                        | match encoding {
                            EcdsaSignatureEncoding::V7Variant0 => Flags::SigHashAllOnly,
                            EcdsaSignatureEncoding::WithHashType => Flags::empty(),
                        },
                    &checker,
                )
                .unwrap(),
        )
    }

    fn signed_multisig(
        encoding: EcdsaSignatureEncoding,
        hash_type: crate::sighash::SighashType,
        digests: [u8; 3],
    ) -> (super::super::Bundle, TxOut) {
        let keys = [1, 2, 3].map(|i| SecretKey::from_secret_bytes([i; 32]).unwrap());
        let public = keys.each_ref().map(|key| key.public_key().serialize());
        let redeem: FromChain =
            Component(check_multisig(2, &public.each_ref().map(|p| p.as_slice()), false).unwrap())
                .weaken();
        let address =
            TransparentAddress::ScriptHash(crate::util::hash160::hash(&redeem.to_bytes()));
        let coin = TxOut::new(Zatoshis::from_u64(10_000).unwrap(), address.script().into());
        let mut builder = TransparentBuilder::empty().with_signature_encoding(encoding);
        builder
            .add_p2sh_input(redeem, OutPoint::new([0; 32], 0), coin.clone())
            .unwrap();
        let mut bundle = builder.build_for_pczt().unwrap();
        let input = &mut bundle.inputs[0];
        input.sighash_type = hash_type;
        for (key, digest) in keys.iter().zip(digests) {
            input.sign(0, |_| [digest; 32], key).unwrap();
        }
        (bundle, coin)
    }

    #[test]
    fn finalizes_with_the_two_signatures_that_verify() {
        use crate::sighash::SighashType;
        for (encoding, hash_type, flags) in [
            (
                EcdsaSignatureEncoding::WithHashType,
                SighashType::NONE,
                Flags::empty(),
            ),
            (
                EcdsaSignatureEncoding::V7Variant0,
                SighashType::ALL,
                Flags::SigHashAllOnly,
            ),
        ] {
            let (mut bundle, coin) = signed_multisig(encoding, hash_type, [1, 0, 0]);
            bundle
                .finalize_spends(|input| {
                    assert_eq!(*input.hash_type(), hash_type);
                    Some([0; 32])
                })
                .unwrap();
            let checker = CallbackTransactionSignatureChecker {
                sighash: &|_, ty| {
                    (ty.raw_bits() == i32::from(hash_type.encode())).then_some([0; 32])
                },
                lock_time: 0,
                is_final: true,
            };
            let script = bundle.inputs[0].script_sig.as_ref().unwrap().to_bytes();
            assert_eq!(
                Raw::from_raw_parts(script, coin.script_pubkey().0.0.clone())
                    .eval(Flags::P2SH | flags, &checker),
                Ok(true)
            );
        }
    }

    #[test]
    fn p2pkh_requires_the_correct_digest_and_can_retry() {
        let sk = SecretKey::from_secret_bytes([1; 32]).unwrap();
        let address = TransparentAddress::from_pubkey_bytes(&sk.public_key().serialize());
        let coin = TxOut::new(Zatoshis::from_u64(10_000).unwrap(), address.script().into());
        let mut builder =
            TransparentBuilder::empty().with_signature_encoding(EcdsaSignatureEncoding::V7Variant0);
        builder
            .add_p2pkh_input(sk.public_key(), OutPoint::new([0; 32], 0), coin)
            .unwrap();
        let mut bundle = builder.build_for_pczt().unwrap();
        bundle.inputs[0].sign(0, |_| [7; 32], &sk).unwrap();
        assert!(matches!(
            bundle.finalize_spends(|_| None),
            Err(SpendFinalizerError::MissingSignatureDigest)
        ));
        assert!(matches!(
            bundle.finalize_spends(|_| Some([8; 32])),
            Err(SpendFinalizerError::InvalidSignature)
        ));
        bundle.finalize_spends(|_| Some([7; 32])).unwrap();
        assert!(bundle.inputs[0].script_sig.is_some());
    }

    #[test]
    fn insufficient_valid_signatures_leave_all_inputs_retryable() {
        let setup = |digests| {
            signed_multisig(
                EcdsaSignatureEncoding::V7Variant0,
                crate::sighash::SighashType::ALL,
                digests,
            )
            .0
        };
        let mut bundle = setup([0, 0, 0]);
        bundle.inputs.extend(setup([1, 0, 1]).inputs);
        let partials: Vec<_> = bundle
            .inputs
            .iter()
            .map(|i| i.partial_signatures.clone())
            .collect();
        assert!(matches!(
            bundle.finalize_spends(|_| Some([0; 32])),
            Err(SpendFinalizerError::MissingSignature)
        ));
        for (input, original) in bundle.inputs.iter().zip(partials) {
            assert_eq!(input.partial_signatures, original);
            assert!(input.script_sig.is_none());
            assert!(input.redeem_script.is_some());
        }
    }

    #[test]
    fn rejects_hash_type_mismatch_even_after_the_threshold_is_met() {
        use crate::sighash::SighashType;
        let (mut bundle, _) = signed_multisig(
            EcdsaSignatureEncoding::WithHashType,
            SighashType::NONE,
            [0; 3],
        );
        let input = &mut bundle.inputs[0];
        input.sighash_type = SighashType::ALL;
        // Replace only the first two partials with ALL signatures. The third remains NONE.
        for i in [1, 2] {
            input
                .sign(
                    0,
                    |_| [0; 32],
                    &SecretKey::from_secret_bytes([i; 32]).unwrap(),
                )
                .unwrap();
        }
        assert!(matches!(
            bundle.finalize_spends(|_| Some([0; 32])),
            Err(SpendFinalizerError::InvalidSignature)
        ));
        assert!(bundle.inputs[0].script_sig.is_none());
    }

    /// The compressed keys can still meet the threshold when the script also has an
    /// uncompressed key.
    #[test]
    fn multisig_finalizes_around_an_uncompressed_key() {
        for encoding in [
            EcdsaSignatureEncoding::WithHashType,
            EcdsaSignatureEncoding::V7Variant0,
        ] {
            assert!(matches!(finalize(&[1, 2], encoding), Ok(true)));
        }
        assert!(matches!(
            finalize(&[0, 1], EcdsaSignatureEncoding::WithHashType),
            Err(SpendFinalizerError::UncompressedPubkeyInScript)
        ));
    }
}
