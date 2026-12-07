use alloc::collections::BTreeSet;
use alloc::vec::Vec;
use core::fmt;

use transparent::{
    bundle::{OutPoint, TxOut},
    pq::{ParameterSet, output::signing_context},
    sighash::TransparentAuthorizingContext,
};
use zcash_protocol::{consensus::NetworkType, value::ZatBalance};
use zcash_script::interpreter::CallbackTransactionSignatureChecker;

use super::KeyOrigin;
use crate::transaction::{
    Authorization, TransactionData,
    builder::{PqSignatureError, PqSigningRequest},
    sighash::{SighashError, V7SignatureHashes},
    sighash_v7::PqSpentOutputs,
    v7::{PqTxOut, TransactionRuleError},
};

impl super::Bundle {
    /// Signs the section's inputs through `sign`. This is the Signer role.
    ///
    /// `tx` is the transaction's effects, extracted from the same PCZT; its PQ parts
    /// come from [`Self::extract_effects`]. For each input without a signature or
    /// `scriptSig`, this
    /// computes the input's PQ signature digest from `tx` and [`Self::coins`], and passes
    /// `sign` a [`PqSigningRequest`] for the key that [`super::Input::body`] names, under
    /// the signing context of `network`. `sign` returns the bare signature, or `None` to
    /// leave the input to another signer.
    ///
    /// An input that already has a signature or a `scriptSig` must spend its coin under
    /// that digest, or this returns [`SignerError::InvalidExistingSignature`]. Another
    /// Signer or a Spend Finalizer may have written it, and the transaction would
    /// otherwise fail only at a validator.
    ///
    /// This checks `tx` against the section, verifies every existing signature and
    /// `scriptSig`, and computes the digest and request of every other input, before it
    /// calls `sign` for the first input. A section that this refuses costs no signature
    /// from any key.
    ///
    /// Each signature must have the parameter set's length and verify against the
    /// request, or this returns an error. This stores the signatures only after `sign`
    /// returned and this checked all of them, so an error leaves the section unchanged.
    ///
    /// This is the unchecked Signer primitive. It signs for whatever key a body names,
    /// and it checks neither the outputs, nor the claimed values, nor the legacy inputs.
    /// A Signer that shows its user what they approve, such as a hardware device, uses
    /// [`Self::checked_signer`] instead.
    pub fn sign<A, E>(
        &mut self,
        tx: &TransactionData<A>,
        network: NetworkType,
        sign: impl FnMut(&PqSigningRequest) -> Result<Option<Vec<u8>>, E>,
    ) -> Result<(), SignerError<E>>
    where
        A: Authorization,
        A::TransparentAuth: TransparentAuthorizingContext,
    {
        let requests = self.signing_requests(tx, network)?;
        self.apply_signatures(requests, sign)
    }

    /// Applies the checks of a Signer that shows its user what they approve, and returns
    /// what to show. This is the checked Signer role: show [`CheckedSigner::review`],
    /// then sign with [`CheckedSigner::sign`].
    ///
    /// `tx` is the transaction's effects, as for [`Self::sign`]. `public_key` is the
    /// signer's own key material. Given a key origin and the coin's parameter set, it
    /// returns the public key that the signer derives at that origin, or `None` if the
    /// signer does not derive a key there, such as for another seed's fingerprint or a
    /// profile or derivation version that the signer does not implement. It must derive
    /// the key from the signer's seed or read it from the signer's own records, never
    /// from the section. A wallet that watches only some origins, such as a window of key
    /// indices, returns `None` for the others, so that an output to a key it would not
    /// find appears as a payment. `public_key` may run once for each input and output
    /// that carries an origin, so a signer with slow key generation keeps the keys it
    /// derived.
    ///
    /// Besides the checks of [`Self::sign`], this refuses the section unless:
    ///
    /// - no two inputs, legacy or PQ, spend one outpoint
    ///   ([`SignerError::DuplicatePrevout`]);
    /// - the claimed values of the coins that the legacy and PQ inputs spend, less the
    ///   values of the legacy and PQ outputs, equal the transparent value pool delta that
    ///   `tx` commits to ([`SignerError::TransparentDeltaMismatch`]);
    /// - `tx` passes [`TransactionData::check_v7_transaction_rules`], so that its value
    ///   pool deltas balance and, unless it is a coinbase transaction, its fee is not
    ///   negative ([`SignerError::TransactionRule`]);
    /// - each input whose origin is the signer's spends the single-key coin of the key at
    ///   that origin ([`SignerError::KeyOriginMismatch`]);
    /// - each output whose origin is the signer's commits to the single-key script of the
    ///   key at that origin ([`SignerError::ForgedChange`]).
    ///
    /// The review lists those outputs as change, and every other PQ or legacy transparent
    /// output as a payment. [`CheckedSigner::sign`] asks only for the inputs whose origin
    /// is the signer's.
    /// `public_key` runs only after the checks that need no key pass. No signer callback
    /// runs unless every check passes.
    pub fn checked_signer<A, E>(
        &mut self,
        tx: &TransactionData<A>,
        network: NetworkType,
        mut public_key: impl FnMut(&KeyOrigin, ParameterSet) -> Result<Option<Vec<u8>>, E>,
    ) -> Result<CheckedSigner<'_>, SignerError<E>>
    where
        A: Authorization,
        A::TransparentAuth: TransparentAuthorizingContext,
    {
        let legacy = tx.transparent_bundle();
        // A transaction that spends one outpoint twice is invalid, so every signature
        // made for it would be wasted.
        let mut spent_outpoints = BTreeSet::new();
        for prevout in legacy
            .into_iter()
            .flat_map(|bundle| bundle.vin.iter().map(|input| input.prevout().clone()))
            .chain(self.inputs.iter().map(super::Input::outpoint))
        {
            if spent_outpoints.contains(&prevout) {
                return Err(SignerError::DuplicatePrevout(prevout));
            }
            spent_outpoints.insert(prevout);
        }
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
        tx.check_transparent_delta(&legacy_coins, &self.coins())
            .map_err(|_| SignerError::TransparentDeltaMismatch)?;
        // The review shows the committed fee. Only a transaction whose value pool deltas
        // balance, with a fee delta that is not positive, commits to the fee it pays.
        tx.check_v7_transaction_rules()
            .map_err(SignerError::TransactionRule)?;
        let requests = self.signing_requests(tx, network)?;

        // The key origin of an input or output is the host's claim. Only the key that the
        // signer derives at that origin makes the input or output the signer's own.
        let mut own_inputs = BTreeSet::new();
        for (index, input) in self.inputs.iter().enumerate() {
            let Some(origin) = &input.key_origin else {
                continue;
            };
            if let Some(key) =
                public_key(origin, input.coin.parameters()).map_err(SignerError::Signer)?
            {
                if input.single_key_public_key() != Some(&key[..]) {
                    return Err(SignerError::KeyOriginMismatch(index));
                }
                own_inputs.insert(index);
            }
        }
        let mut payments = Vec::new();
        let mut change = Vec::new();
        for (index, output) in self.outputs.iter().enumerate() {
            let key = match &output.key_origin {
                Some(origin) => {
                    public_key(origin, output.txout.parameters()).map_err(SignerError::Signer)?
                }
                None => None,
            };
            match key {
                Some(key) if output.is_single_key_output_of(&key) => change.push(output.txout),
                Some(_) => return Err(SignerError::ForgedChange(index)),
                None => payments.push(output.txout),
            }
        }
        // The signer cannot prove that a legacy output is its own, so each one is a payment.
        let legacy_payments = legacy.map_or_else(Vec::new, |bundle| bundle.vout.clone());
        let fee = tx
            .v7_fields()
            .map_or(ZatBalance::zero(), |fields| -fields.value_deltas.fee);
        Ok(CheckedSigner {
            requests: requests
                .into_iter()
                .filter(|request| own_inputs.contains(&request.pq_input()))
                .collect(),
            review: SignerReview {
                payments,
                legacy_payments,
                change,
                fee,
            },
            bundle: self,
        })
    }

    /// Asks `sign` for each request in turn and checks each signature it returns against
    /// the request. Stores the signatures only after every request succeeds, so a refused
    /// batch leaves the section unchanged.
    fn apply_signatures<E>(
        &mut self,
        requests: Vec<PqSigningRequest>,
        mut sign: impl FnMut(&PqSigningRequest) -> Result<Option<Vec<u8>>, E>,
    ) -> Result<(), SignerError<E>> {
        let mut signatures = Vec::with_capacity(requests.len());
        for request in requests {
            if let Some(signature) = sign(&request).map_err(SignerError::Signer)? {
                request.check(&signature).map_err(SignerError::Signature)?;
                signatures.push((request.pq_input(), signature));
            }
        }
        for (index, signature) in signatures {
            self.inputs[index].signature = Some(signature);
        }
        Ok(())
    }

    /// Checks `tx` against the section and returns the signing request of every input
    /// that has neither a signature nor a `scriptSig`, in input order.
    ///
    /// The Signer calls no signer callback until this succeeds for every input, so that a
    /// refused section releases no signature.
    fn signing_requests<A, E>(
        &self,
        tx: &TransactionData<A>,
        network: NetworkType,
    ) -> Result<Vec<PqSigningRequest>, SignerError<E>>
    where
        A: Authorization,
        A::TransparentAuth: TransparentAuthorizingContext,
    {
        if !self.has_effects_of(tx) {
            return Err(SignerError::EffectsMismatch);
        }
        let sighashes = V7SignatureHashes::new(tx).map_err(SignerError::Sighash)?;
        // Every digest commits to every coin, so the coins' digest is computed once.
        let coins = self.coins();
        let spent = PqSpentOutputs::new(&coins);
        let mut requests = Vec::new();
        for (index, input) in self.inputs.iter().enumerate() {
            let digest = *sighashes
                .pq_signature_hash_with(index, &spent)
                .map_err(SignerError::Sighash)?
                .as_ref();
            if let Some(script_sig) = &input.script_sig {
                // Parsing and merging keep any signature in agreement with the
                // `scriptSig`, so verifying the `scriptSig` covers both.
                let checker = CallbackTransactionSignatureChecker {
                    sighash: &|_, _| Some(digest),
                    lock_time: i64::from(tx.lock_time()),
                    is_final: input.effective_sequence() == u32::MAX,
                };
                let spends =
                    input
                        .coin
                        .pq_output()
                        .verify_spend(network, &script_sig.0.0, &checker);
                if !matches!(spends, Ok(true)) {
                    return Err(SignerError::InvalidExistingSignature(index));
                }
                continue;
            }
            let public_key = input
                .single_key_public_key()
                .ok_or(SignerError::UnsupportedBody(index))?
                .to_vec();
            let parameters = input.coin.parameters();
            let request = PqSigningRequest::new(
                index,
                parameters,
                public_key,
                digest,
                signing_context(network, parameters),
            );
            match &input.signature {
                Some(signature) => request
                    .check(signature)
                    .map_err(|_| SignerError::InvalidExistingSignature(index))?,
                None => requests.push(request),
            }
        }
        Ok(requests)
    }

    /// Returns `true` if the PQ inputs and outputs of `tx` have exactly this section's
    /// effects: the same inputs, with the same sequence numbers, and the same outputs.
    fn has_effects_of<A: Authorization>(&self, tx: &TransactionData<A>) -> bool {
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

/// A PCZT section that passed the checks of [`Bundle::checked_signer`], with what its
/// Signer shows the user before it signs.
///
/// It borrows the section, so the section cannot change between the review and the
/// signatures.
///
/// [`Bundle::checked_signer`]: super::Bundle::checked_signer
#[derive(Debug)]
pub struct CheckedSigner<'a> {
    bundle: &'a mut super::Bundle,
    /// The requests of the signer's own inputs that have no signature yet, in input order.
    requests: Vec<PqSigningRequest>,
    review: SignerReview,
}

impl CheckedSigner<'_> {
    /// What the Signer shows its user before it signs.
    pub fn review(&self) -> &SignerReview {
        &self.review
    }

    /// Signs the signer's own inputs through `sign`, as [`Bundle::sign`] does, and asks
    /// for no other input. Call this only after the user approves [`Self::review`].
    ///
    /// [`Bundle::sign`]: super::Bundle::sign
    pub fn sign<E>(
        self,
        sign: impl FnMut(&PqSigningRequest) -> Result<Option<Vec<u8>>, E>,
    ) -> Result<(), SignerError<E>> {
        self.bundle.apply_signatures(self.requests, sign)
    }
}

/// What a checked Signer shows its user about the transaction's transparent outputs and
/// its fee.
///
/// The transaction's shielded outputs are in the PCZT's shielded sections, and a Signer
/// reviews those too.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignerReview {
    payments: Vec<PqTxOut>,
    legacy_payments: Vec<TxOut>,
    change: Vec<PqTxOut>,
    fee: ZatBalance,
}

impl SignerReview {
    /// The PQ outputs that the Signer did not prove to be its own, in output order. A
    /// Signer shows each one, with its value and its full receiver, as a payment.
    pub fn payments(&self) -> &[PqTxOut] {
        &self.payments
    }

    /// The legacy transparent outputs, in output order. The Signer cannot prove that a
    /// legacy output is its own, so it shows each one, with its value and its address, as
    /// a payment.
    pub fn legacy_payments(&self) -> &[TxOut] {
        &self.legacy_payments
    }

    /// The PQ outputs whose commitment the Signer recomputed from a key that it derived
    /// at the output's key origin, in output order.
    pub fn change(&self) -> &[PqTxOut] {
        &self.change
    }

    /// The fee that the transaction commits to: its negated fee pool delta (ZIP 2002). A
    /// Signer shows this, never a fee computed from the claimed values of the coins.
    pub fn fee(&self) -> ZatBalance {
        self.fee
    }
}

/// Errors that can occur while signing the PQ inputs of a PCZT.
#[derive(Debug)]
pub enum SignerError<E> {
    /// The transaction's PQ inputs and outputs do not have this PCZT section's effects.
    EffectsMismatch,
    /// A signature digest could not be computed. The transaction is not v7, or its
    /// transparent previous outputs do not match its inputs.
    Sighash(SighashError),
    /// The input at this index does not spend a single-key coin, so no one key signs it.
    UnsupportedBody(usize),
    /// The input at this index already has a signature or a `scriptSig` that does not
    /// spend its coin under the transaction's digest and the network's signing context.
    InvalidExistingSignature(usize),
    /// Two inputs of the transaction, legacy or PQ, spend this outpoint.
    DuplicatePrevout(OutPoint),
    /// The claimed values of the coins that the legacy and PQ inputs spend, less the values
    /// of the legacy and PQ outputs, are not the transparent value pool delta that the
    /// transaction commits to.
    TransparentDeltaMismatch,
    /// The transaction breaks a consensus rule that a v7 transaction decides by itself,
    /// such as the balance of its value pool deltas or the sign of its fee
    /// ([`TransactionData::check_v7_transaction_rules`]).
    TransactionRule(TransactionRuleError),
    /// The input at this index names a key origin of the signer, and does not spend the
    /// single-key coin of the key at that origin.
    KeyOriginMismatch(usize),
    /// The output at this index names a key origin of the signer, and does not commit to
    /// the single-key script of the key at that origin. A host that labels its own output
    /// as the signer's change makes this.
    ForgedChange(usize),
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
            Self::Sighash(e) => write!(f, "cannot compute a PQ signature digest: {e}"),
            Self::UnsupportedBody(index) => {
                write!(f, "PQ input {index} does not spend a single-key coin")
            }
            Self::InvalidExistingSignature(index) => write!(
                f,
                "PQ input {index} has a signature or scriptSig that does not spend its coin"
            ),
            Self::DuplicatePrevout(prevout) => {
                write!(f, "two inputs of the transaction spend outpoint {prevout:?}")
            }
            Self::TransparentDeltaMismatch => f.write_str(
                "the claimed values of the spent coins do not match the transparent value pool delta",
            ),
            Self::TransactionRule(e) => write!(f, "the transaction is invalid: {e}"),
            Self::KeyOriginMismatch(index) => write!(
                f,
                "PQ input {index} does not spend the coin of the key at its key origin"
            ),
            Self::ForgedChange(index) => write!(
                f,
                "PQ output {index} does not pay the key at its key origin"
            ),
            Self::Signer(e) => write!(f, "the PQ signer failed: {e}"),
            Self::Signature(e) => e.fmt(f),
        }
    }
}

impl<E: fmt::Debug + fmt::Display> core::error::Error for SignerError<E> {}
