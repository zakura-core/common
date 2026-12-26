use alloc::collections::BTreeMap;
use alloc::vec::Vec;
use core::fmt;

use transparent::{bundle::TxOut, sighash::TransparentAuthorizingContext};
use zcash_script::interpreter::CallbackTransactionSignatureChecker;

use super::summary::PaymentSummary;
use super::{KeyOrigin, ParseError, body_matches_commitment, script_spends};
use crate::transaction::{
    Authorization, TransactionData,
    builder::{PqSignatureError, PqSigningRequest},
    sighash::{SighashError, V7SignatureHashes},
    v7::{PqSighashVariant, TransactionRuleError},
};

impl super::Bundle {
    /// Signs the section's inputs through `sign`. This is the Signer role.
    ///
    /// `tx` is the transaction's effects, extracted from the same PCZT; its PQ parts
    /// come from [`Self::extract_effects`]. For each input without an `input_script`, with
    /// a present `body`, and with fewer signatures than its body requires, this checks
    /// that `body` hashes to the spent coin's commitment ([ZIP 374]), computes the input's
    /// PQ signature digest from `tx` and [`Self::coins`], and passes `sign` a
    /// [`PqSigningRequest`] for each key that `body` names and that has no signature yet.
    /// `sign` returns the bare signature, or `None` for a key it does not hold, which
    /// leaves that key to another signer. Once an input has as many signatures as its body
    /// requires, `sign` is not asked for more, so no key spends a signature the spend
    /// cannot use.
    ///
    /// An input whose `body` was redacted (`None`) is skipped for signing, since a Redactor
    /// removes `body` for parties that do not sign that input; any existing
    /// `partial_signatures` on it are still verified.
    ///
    /// Existing `input_script` values must pass spend verification. On inputs without
    /// a script, each partial signature must verify and use the smallest qualifying
    /// counters. Either failure returns [`SignerError::InvalidExistingSignature`].
    ///
    /// This checks `tx` against the section, verifies every existing signature and
    /// `input_script`, and computes the digest and request of every other input, before it
    /// calls `sign` for the first input. A section that this refuses costs no signature
    /// from any key.
    ///
    /// Each returned signature must verify against the request and use the smallest
    /// qualifying counters. An error leaves the section unchanged.
    ///
    /// When the inputs share one authorization ([`Self::sighash_variant`]), `sign` is asked
    /// only for the first input's keys, every request carries the one shared digest, and a
    /// k-of-n first input takes k signatures, which separate Signers may each add. `tx`
    /// must select the shared variant too, as [`Self::extract_effects`] makes it, and its
    /// v7 rules then require the NU9 branch and no legacy inputs.
    ///
    /// Before anything else this checks the section's shared authorization conditions
    /// (see [`Self::sighash_variant`]) and returns [`SignerError::SharedSection`] if they
    /// fail: inputs that disagree on the marker, or a shared section whose later input
    /// carries a signature or a non-empty script.
    ///
    /// The wallet verifies ownership and approves payments before signing.
    ///
    /// [ZIP 374]: https://zips.z.cash/zip-0374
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
    /// ([`super::Input::key_origins`]) has `seed_fingerprint` and `coin_type` matching
    /// `Global.coin_type` ([ZIP 374]), and is passed that origin with the request. See
    /// [`PreparedSigner::sign_by_origin`] for what `sign` must check.
    ///
    /// [ZIP 374]: https://zips.z.cash/zip-0374
    pub fn sign_by_origin<A, E>(
        &mut self,
        tx: &TransactionData<A>,
        seed_fingerprint: &[u8; 32],
        coin_type: u32,
        sign: impl FnMut(&PqSigningRequest, &KeyOrigin) -> Result<Option<Vec<u8>>, E>,
    ) -> Result<(), SignerError<E>>
    where
        A: Authorization,
        A::TransparentAuth: TransparentAuthorizingContext,
    {
        self.prepare_signing(tx)?
            .sign_by_origin(seed_fingerprint, coin_type, sign)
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
        let variant = self
            .check_shared_section()
            .map_err(SignerError::SharedSection)?;
        if !self.has_effects_of(tx, variant) {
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
        let requests = self.signing_requests(tx, variant)?;
        let summary =
            PaymentSummary::new(tx, &legacy_coins, &coins).ok_or(SignerError::Unsummarizable)?;

        Ok(PreparedSigner {
            bundle: self,
            requests,
            summary,
        })
    }

    /// Checks `tx` against the section and returns a signing request for every unsigned
    /// key of every input that has no `input_script`, has a present `body`, and has fewer
    /// signatures than its body requires, in input order and then in the order the body
    /// names the keys.
    ///
    /// The Signer calls no signer callback until this succeeds for every input, so that a
    /// refused section releases no signature.
    fn signing_requests<A, E>(
        &self,
        tx: &TransactionData<A>,
        variant: PqSighashVariant,
    ) -> Result<Vec<PqSigningRequest>, SignerError<E>>
    where
        A: Authorization,
        A::TransparentAuth: TransparentAuthorizingContext,
    {
        // Every digest commits to every coin, so preparation hashes the coins once.
        let coins = self.coins();
        let sighashes = V7SignatureHashes::new(tx, &coins).map_err(SignerError::Sighash)?;
        let shared = variant == PqSighashVariant::Shared;
        let mut requests = Vec::new();
        for (index, input) in self.inputs.iter().enumerate() {
            // Only the first input of a shared authorization is signed. The section check
            // has refused a later one carrying anything but the empty script that the
            // Spend Finalizer writes.
            if shared && index > 0 {
                continue;
            }
            let digest = *sighashes
                .pq_signature_hash(index)
                .map_err(SignerError::Sighash)?
                .as_ref();
            if let Some(input_script) = &input.input_script {
                let checker = CallbackTransactionSignatureChecker {
                    sighash: &|_, _| Some(digest),
                    lock_time: i64::from(tx.lock_time()),
                    is_final: input.effective_sequence() == u32::MAX,
                };
                if !script_spends(&input.coin, input_script, &checker, shared) {
                    return Err(SignerError::InvalidExistingSignature(index));
                }
                continue;
            }
            // A coin whose pair no rules define has no single-key script. Parsing and the
            // builder already refuse one.
            let parameters = input
                .coin
                .parameters()
                .ok_or(SignerError::UnsupportedBody(index))?;
            let Some(body) = input.body.as_deref() else {
                // `body` was redacted (e.g. another party signs this input); still verify
                // any existing partial signatures carried on it.
                for (public_key, signature) in &input.partial_signatures {
                    PqSigningRequest::new(index, parameters, public_key.clone(), digest)
                        .check(signature)
                        .map_err(|_| SignerError::InvalidExistingSignature(index))?;
                }
                continue;
            };
            // ZIP 374: before signing a PQ input, verify that `body` hashes to `commitment`.
            if !body_matches_commitment(body, input.coin.commitment()) {
                return Err(SignerError::EffectsMismatch);
            }
            let (required, keys) = input
                .signing_keys()
                .ok_or(SignerError::UnsupportedBody(index))?;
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
    /// effects: the same inputs with the same sequence numbers, `tx.lock_time()`
    /// satisfying every PQ input's required lock-time constraints, the same outputs, and
    /// the same signing variant, so that a shared section signs only a transaction whose
    /// inputs share one authorization, and an individual section only one whose do not.
    /// `variant` is the section's own, which the caller has checked.
    pub(super) fn has_effects_of<A: Authorization>(
        &self,
        tx: &TransactionData<A>,
        variant: PqSighashVariant,
    ) -> bool {
        let (inputs, outputs, tx_variant) = tx
            .pq_parts()
            .map_or((&[][..], &[][..], PqSighashVariant::Individual), |parts| {
                (parts.inputs(), parts.outputs(), parts.sighash_variant())
            });
        let has_legacy_inputs = tx.transparent_bundle().is_some_and(|b| !b.vin.is_empty());
        tx_variant == variant
            && inputs.len() == self.inputs.len()
            && self.matches_lock_time(tx.lock_time(), has_legacy_inputs)
            && outputs.len() == self.outputs.len()
            && inputs.iter().zip(&self.inputs).all(|(txin, input)| {
                *txin.prevout() == input.outpoint() && txin.sequence() == input.effective_sequence()
            })
            && outputs
                .iter()
                .zip(&self.outputs)
                .all(|(txout, output)| *txout == output.txout)
    }

    fn matches_lock_time(&self, lock_time: u32, has_legacy_inputs: bool) -> bool {
        if has_legacy_inputs {
            // Only the outer PCZT has the legacy inputs' requirements.
            return self
                .inputs
                .iter()
                .all(|input| input.satisfies_lock_time(lock_time));
        }

        let constrained = self.inputs.iter().filter(|input| {
            input.required_height_lock_time.is_some() || input.required_time_lock_time.is_some()
        });
        // Each constrained input must support the selected type. Height wins a tie.
        if constrained
            .clone()
            .all(|input| input.required_height_lock_time.is_some())
        {
            // With no requirements the outer PCZT supplies the fallback.
            constrained
                .filter_map(|input| input.required_height_lock_time)
                .max()
                .is_none_or(|height| lock_time == height)
        } else {
            constrained
                .clone()
                .all(|input| input.required_time_lock_time.is_some())
                && constrained
                    .filter_map(|input| input.required_time_lock_time)
                    .max()
                    == Some(lock_time)
        }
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
    /// `sign` is asked only for a key whose origin has `seed_fingerprint` and `coin_type`
    /// equal to `Global.coin_type` ([ZIP 374]), and is passed that origin. A key without an
    /// origin, with another seed's fingerprint, an unusable derivation path, an unsupported ZIP, or a mismatched coin type is left
    /// unsigned. The origin is the host's claim: before it signs, `sign` MUST derive the
    /// key at the origin, using [`KeyOrigin::zip_number`] and [`KeyOrigin::path`], refuse any disallowed
    /// scope (such as ZIP 333's `scope == 1` while initial restrictions apply), and return
    /// `None` unless the derived public key is [`PqSigningRequest::public_key`]. A
    /// signature by any other key does not verify against the request, so this returns
    /// [`SignerError::Signature`] and stores none of the call's signatures.
    ///
    /// [ZIP 374]: https://zips.z.cash/zip-0374
    pub fn sign_by_origin<E>(
        self,
        seed_fingerprint: &[u8; 32],
        coin_type: u32,
        mut sign: impl FnMut(&PqSigningRequest, &KeyOrigin) -> Result<Option<Vec<u8>>, E>,
    ) -> Result<(), SignerError<E>> {
        self.sign_requests(|request, key_origin| match key_origin {
            Some(key_origin)
                if key_origin.seed_fingerprint() == seed_fingerprint
                    && key_origin.path().first() == Some(&coin_type)
                    && super::parse::check_key_origin(
                        key_origin,
                        request.parameters().scheme(),
                    )
                    .is_ok()
                    && matches!(key_origin.zip_number(), 333 | 48) =>
            {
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
    /// This input already has an invalid or noncanonical partial signature, or its
    /// `input_script` does not spend its coin under the transaction's digest.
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
    /// The signer callback returned a malformed, invalid or noncanonical signature.
    Signature(PqSignatureError),
    /// The section breaks a condition of shared authorization that it decides: its inputs
    /// disagree on the marker, or it shares and, for example, an input after the first
    /// carries a signature or a non-empty script.
    SharedSection(ParseError),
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
                "PQ input {index} has an invalid or noncanonical partial signature or an invalid input script"
            ),
            Self::TransparentDeltaMismatch => f.write_str(
                "the claimed values of the spent coins do not match the transparent value pool delta",
            ),
            Self::Unsummarizable => {
                f.write_str("the transaction's payments cannot be summarized for review")
            }
            Self::Signer(e) => write!(f, "the PQ signer failed: {e}"),
            Self::Signature(e) => e.fmt(f),
            Self::SharedSection(e) => e.fmt(f),
        }
    }
}

impl<E: fmt::Debug + fmt::Display> core::error::Error for SignerError<E> {}
