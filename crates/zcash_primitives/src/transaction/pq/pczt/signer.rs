use alloc::collections::BTreeMap;
use alloc::vec::Vec;
use core::fmt;

use transparent::{bundle::TxOut, sighash::TransparentAuthorizingContext};
use zcash_script::interpreter::CallbackTransactionSignatureChecker;

use super::KeyOrigin;
use super::summary::PaymentSummary;
use crate::transaction::{
    Authorization, TransactionData,
    builder::{PqSignatureError, PqSigningRequest},
    sighash::{SighashError, V7SignatureHashes},
    v7::TransactionRuleError,
};

impl super::Bundle {
    /// Signs the section's inputs through `sign`. This is the Signer role.
    ///
    /// `tx` is the transaction's effects, extracted from the same PCZT; its PQ parts
    /// come from [`Self::extract_effects`]. For each input without a `scriptSig` and with
    /// fewer signatures than its body requires, this computes the input's PQ signature
    /// digest from `tx` and [`Self::coins`], and passes `sign` a [`PqSigningRequest`] for
    /// each key that [`super::Input::body`] names and that has no signature yet. `sign`
    /// returns the bare signature, or `None` for a key it does not hold, which leaves that
    /// key to another signer. Once an input has as many signatures as its body requires,
    /// `sign` is not asked for more, so no key spends a signature the spend cannot use.
    ///
    /// Every `scriptSig` an input already has, and every signature of an input without
    /// one, must be valid under that digest, or this returns
    /// [`SignerError::InvalidExistingSignature`]. Another Signer or a Spend Finalizer may
    /// have written it, and the transaction would otherwise fail only at a validator. A
    /// threshold input's `scriptSig` may leave out signatures that the input still lists;
    /// those are not used, and the Spend Finalizer drops them.
    ///
    /// This checks `tx` against the section, verifies every existing signature and
    /// `scriptSig`, and computes the digest and request of every other input, before it
    /// calls `sign` for the first input. A section that this refuses costs no signature
    /// from any key.
    ///
    /// Each signature must have the parameter set's length and verify against the
    /// request, or this returns an error. An error leaves the section unchanged.
    ///
    /// The wallet verifies ownership and approves payments before signing.
    pub fn sign<A, E>(
        &mut self,
        tx: &TransactionData<A>,
        sign: impl FnMut(&PqSigningRequest) -> Result<Option<Vec<u8>>, E>,
    ) -> Result<(), SignerError<E>>
    where
        A: Authorization,
        A::TransparentAuth: TransparentAuthorizingContext,
    {
        self.prepare_signing(tx)?.sign(sign)
    }

    /// Signs the section's inputs with the keys that a signer derives from their key
    /// origins. This is the Signer role for a signer that holds a seed, such as a threshold
    /// cosigner, which finds its keys by their origins instead of by their public keys.
    ///
    /// This is [`Self::sign`], except that `sign` is asked only for the keys whose origin
    /// ([`super::Input::key_origins`]) has the seed fingerprint `seed_fingerprint`, and is
    /// passed that origin with the request. See [`PreparedSigner::sign_by_origin`] for what
    /// `sign` must check.
    pub fn sign_by_origin<A, E>(
        &mut self,
        tx: &TransactionData<A>,
        seed_fingerprint: &[u8; 32],
        sign: impl FnMut(&PqSigningRequest, &KeyOrigin) -> Result<Option<Vec<u8>>, E>,
    ) -> Result<(), SignerError<E>>
    where
        A: Authorization,
        A::TransparentAuth: TransparentAuthorizingContext,
    {
        self.prepare_signing(tx)?
            .sign_by_origin(seed_fingerprint, sign)
    }

    /// Checks v7 transaction rules, outpoints, claimed coin values, and existing
    /// signatures before preparing the unsigned inputs. The returned signer borrows
    /// the bundle so a wallet can review it before releasing any signatures, and gives the
    /// [`PaymentSummary`] of the transaction for that review.
    ///
    /// Returns [`SignerError::Unsummarizable`] for a coinbase transaction, which pays no
    /// fee, or one whose totals are out of the range of amounts.
    pub fn prepare_signing<A, E>(
        &mut self,
        tx: &TransactionData<A>,
    ) -> Result<PreparedSigner<'_>, SignerError<E>>
    where
        A: Authorization,
        A::TransparentAuth: TransparentAuthorizingContext,
    {
        if !self.has_effects_of(tx) {
            return Err(SignerError::EffectsMismatch);
        }
        tx.check_v7_transaction_rules()
            .map_err(SignerError::TransactionRule)?;
        let legacy = tx.transparent_bundle();
        // The values of the spent coins are the host's claims. Every digest commits to
        // them, so a claim that disagrees with the committed delta makes the transaction
        // invalid, and a review computed from it shows the wrong fee.
        let legacy_coins = legacy.map_or_else(Vec::new, |bundle| {
            let auth = &bundle.authorization;
            auth.input_amounts()
                .into_iter()
                .zip(auth.input_scriptpubkeys())
                .map(|(value, script_pubkey)| TxOut::new(value, script_pubkey))
                .collect()
        });
        let coins = self.coins();
        tx.check_transparent_delta(&legacy_coins, &coins)
            .map_err(|_| SignerError::TransparentDeltaMismatch)?;
        let requests = self.signing_requests(tx)?;
        let summary =
            PaymentSummary::new(tx, &legacy_coins, &coins).ok_or(SignerError::Unsummarizable)?;

        Ok(PreparedSigner {
            bundle: self,
            requests,
            summary,
        })
    }

    /// Checks `tx` against the section and returns a signing request for every unsigned
    /// key of every input that has no `scriptSig` and fewer signatures than its body
    /// requires, in input order and then in the order the body names the keys.
    ///
    /// The Signer calls no signer callback until this succeeds for every input, so that a
    /// refused section releases no signature.
    fn signing_requests<A, E>(
        &self,
        tx: &TransactionData<A>,
    ) -> Result<Vec<PqSigningRequest>, SignerError<E>>
    where
        A: Authorization,
        A::TransparentAuth: TransparentAuthorizingContext,
    {
        // Every digest commits to every coin, so preparation hashes the coins once.
        let coins = self.coins();
        let sighashes = V7SignatureHashes::new(tx, &coins).map_err(SignerError::Sighash)?;
        let mut requests = Vec::new();
        for (index, input) in self.inputs.iter().enumerate() {
            let digest = *sighashes
                .pq_signature_hash(index)
                .map_err(SignerError::Sighash)?
                .as_ref();
            if let Some(script_sig) = &input.script_sig {
                // Parsing and merging keep the signatures in agreement with the
                // `scriptSig`, so verifying the `scriptSig` covers every signature it
                // uses. A threshold input may list more, which nothing will use.
                let checker = CallbackTransactionSignatureChecker {
                    sighash: &|_, _| Some(digest),
                    lock_time: i64::from(tx.lock_time()),
                    is_final: input.effective_sequence() == u32::MAX,
                };
                let spends = input
                    .coin
                    .pq_output()
                    .verify_spend(&script_sig.0.0, &checker);
                if !matches!(spends, Ok(true)) {
                    return Err(SignerError::InvalidExistingSignature(index));
                }
                continue;
            }
            let (required, keys) = input
                .signing_keys()
                .ok_or(SignerError::UnsupportedBody(index))?;
            let parameters = input.coin.parameters();
            let mut unsigned = Vec::new();
            for public_key in keys {
                let signature = input.partial_signatures.get(&public_key);
                let request = PqSigningRequest::new(index, parameters, public_key, digest);
                match signature {
                    Some(signature) => request
                        .check(signature)
                        .map_err(|_| SignerError::InvalidExistingSignature(index))?,
                    None => unsigned.push(request),
                }
            }
            if input.partial_signatures.len() < required {
                requests.extend(unsigned);
            }
        }
        Ok(requests)
    }

    /// Returns `true` if the PQ inputs and outputs of `tx` have exactly this section's
    /// effects: the same inputs, with the same sequence numbers, and the same outputs.
    pub(super) fn has_effects_of<A: Authorization>(&self, tx: &TransactionData<A>) -> bool {
        let (inputs, outputs) = tx.pq_parts().map_or((&[][..], &[][..]), |parts| {
            (parts.inputs(), parts.outputs())
        });
        inputs.len() == self.inputs.len()
            && outputs.len() == self.outputs.len()
            && inputs.iter().zip(&self.inputs).all(|(txin, input)| {
                *txin.prevout() == input.outpoint() && txin.sequence() == input.effective_sequence()
            })
            && outputs
                .iter()
                .zip(&self.outputs)
                .all(|(txout, output)| *txout == output.txout)
    }
}

/// A validated PQ section and its unsigned requests in input order.
#[derive(Debug)]
pub struct PreparedSigner<'a> {
    bundle: &'a mut super::Bundle,
    requests: Vec<PqSigningRequest>,
    summary: PaymentSummary,
}

impl PreparedSigner<'_> {
    /// The section whose inputs and outputs the wallet can now review.
    pub fn bundle(&self) -> &super::Bundle {
        self.bundle
    }

    /// What the transaction pays: each output and its value, the value it spends, and its
    /// fee. A hardware signer's policy layer shows and checks this before it signs; see
    /// [`PaymentSummary`].
    ///
    /// It exists only once [`super::Bundle::prepare_signing`] has checked the transaction's
    /// effects against the section and the claimed coin values against the value pool
    /// delta, so it describes the transaction that the signatures commit to.
    pub fn payment_summary(&self) -> &PaymentSummary {
        &self.summary
    }

    /// Verifies the entire batch before storing any signature.
    pub fn sign<E>(
        self,
        mut sign: impl FnMut(&PqSigningRequest) -> Result<Option<Vec<u8>>, E>,
    ) -> Result<(), SignerError<E>> {
        self.sign_requests(|request, _| sign(request))
    }

    /// Verifies and stores each signature that the caller makes with a key it derives from
    /// the key's origin.
    ///
    /// `sign` is asked only for a key whose origin has the seed fingerprint
    /// `seed_fingerprint`, and is passed that origin. A key without an origin, or with
    /// another seed's, is left to another signer. The origin is the host's claim: before it
    /// signs, `sign` MUST derive the key at the origin, in the tree that
    /// [`KeyOrigin::tree`] names, and return `None` unless the derived public key is
    /// [`PqSigningRequest::public_key`], which is a key that the input's body names. A
    /// signature by any other key does not verify against the request, so this returns
    /// [`SignerError::Signature`] and stores none of the call's signatures.
    ///
    /// Parsing and the Updater keep each origin in the tree of its body's kind, so a
    /// threshold input's origins are all ZIP 48 cosigner keys and a single-key input's
    /// origin is a ZIP 333 key.
    pub fn sign_by_origin<E>(
        self,
        seed_fingerprint: &[u8; 32],
        mut sign: impl FnMut(&PqSigningRequest, &KeyOrigin) -> Result<Option<Vec<u8>>, E>,
    ) -> Result<(), SignerError<E>> {
        self.sign_requests(|request, key_origin| match key_origin {
            Some(key_origin) if key_origin.seed_fingerprint() == seed_fingerprint => {
                sign(request, key_origin)
            }
            _ => Ok(None),
        })
    }

    /// Asks `sign` for each request's signature, passing the origin of the request's key if
    /// the section has one, and verifies each signature it returns. Stores them only once
    /// every one has verified.
    fn sign_requests<E>(
        self,
        mut sign: impl FnMut(&PqSigningRequest, Option<&KeyOrigin>) -> Result<Option<Vec<u8>>, E>,
    ) -> Result<(), SignerError<E>> {
        let mut signatures = Vec::with_capacity(self.requests.len());
        let mut staged = BTreeMap::<usize, usize>::new();
        for request in self.requests {
            let input = &self.bundle.inputs[request.pq_input()];
            let required = input.signing_keys().map_or(0, |(required, _)| required);
            let staged_here = staged.get(&request.pq_input()).copied().unwrap_or(0);
            if input.partial_signatures.len() + staged_here >= required {
                continue;
            }
            let key_origin = input.key_origins.get(request.public_key());
            if let Some(signature) = sign(&request, key_origin).map_err(SignerError::Signer)? {
                request.check(&signature).map_err(SignerError::Signature)?;
                *staged.entry(request.pq_input()).or_default() += 1;
                signatures.push((request.pq_input(), request.public_key().to_vec(), signature));
            }
        }
        for (index, public_key, signature) in signatures {
            self.bundle.inputs[index]
                .partial_signatures
                .insert(public_key, signature);
        }
        Ok(())
    }
}

/// Errors that can occur while signing the PQ inputs of a PCZT.
#[derive(Debug)]
pub enum SignerError<E> {
    /// The transaction's PQ inputs and outputs do not have this PCZT section's effects.
    EffectsMismatch,
    /// The transaction violates a v7 transaction-local rule.
    TransactionRule(TransactionRuleError),
    /// A signature digest could not be computed. The transaction is not v7, or its
    /// transparent previous outputs do not match its inputs.
    Sighash(SighashError),
    /// The input at this index spends a coin that is neither single-key nor a threshold,
    /// so this Signer cannot tell which keys sign it.
    UnsupportedBody(usize),
    /// The input at this index already has a signature or a `scriptSig` that does not
    /// spend its coin under the transaction's digest.
    InvalidExistingSignature(usize),
    /// The claimed values of the coins that the legacy and PQ inputs spend, less the values
    /// of the legacy and PQ outputs, are not the transparent value pool delta that the
    /// transaction commits to.
    TransparentDeltaMismatch,
    /// The transaction has no [`PaymentSummary`]: it is a coinbase transaction, which pays
    /// no fee, or a total of its values is outside the range of amounts.
    Unsummarizable,
    /// A signer callback failed.
    Signer(E),
    /// The signer callback returned a signature that is the wrong length or does not
    /// verify.
    Signature(PqSignatureError),
}

impl<E: fmt::Display> fmt::Display for SignerError<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EffectsMismatch => {
                f.write_str("the transaction's PQ inputs and outputs do not match the PCZT's")
            }
            Self::TransactionRule(e) => e.fmt(f),
            Self::Sighash(e) => write!(f, "cannot compute a PQ signature digest: {e}"),
            Self::UnsupportedBody(index) => write!(
                f,
                "PQ input {index} spends a coin that is neither single-key nor a threshold"
            ),
            Self::InvalidExistingSignature(index) => write!(
                f,
                "PQ input {index} has a signature or scriptSig that does not spend its coin"
            ),
            Self::TransparentDeltaMismatch => f.write_str(
                "the claimed values of the spent coins do not match the transparent value pool delta",
            ),
            Self::Unsummarizable => {
                f.write_str("the transaction's payments cannot be summarized for review")
            }
            Self::Signer(e) => write!(f, "the PQ signer failed: {e}"),
            Self::Signature(e) => e.fmt(f),
        }
    }
}

impl<E: fmt::Debug + fmt::Display> core::error::Error for SignerError<E> {}
