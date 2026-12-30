//! Change only the input to the affected digest. Keep the wire bytes intact.
use super::{Evaluation, RuleMutation::*};
use crate::reference::{digest::hash, *};

impl Evaluation {
    pub(crate) fn txid(self, tx: &Transaction) -> [u8; 32] {
        let Some(bundle) = &tx.ironwood else {
            return tx.txid();
        };
        let Some(change @ (IdDropsMemos | IdIgnoresPayloadOrder)) = self.0 else {
            return tx.txid();
        };
        let mut parts = bundle.effects_parts();
        if change == IdDropsMemos {
            parts.memos.clear();
        } else {
            parts.payloads.sort_unstable();
        }
        let mut effects = tx.effects_digests();
        let (_, digest) = effects
            .iter_mut()
            .find(|(id, _)| *id == IRONWOOD)
            .expect("Ironwood effects");
        *digest = bundle.digest_parts(parts);
        tx.txid_from_effects(&effects)
    }

    pub(crate) fn auth_commitment(self, tx: &Transaction) -> [u8; 32] {
        let Some(bundle) = &tx.ironwood else {
            return tx.auth_commitment();
        };
        let bytes = match self.0 {
            Some(AuthDropsAnchor) => bundle.auth()[32..].to_vec(),
            Some(AuthDropsApproval) => Ironwood {
                approval: None,
                ..bundle.clone()
            }
            .auth(),
            _ => return tx.auth_commitment(),
        };
        let mut auth = tx.auth_digests();
        let (_, digest) = auth
            .iter_mut()
            .find(|(id, _)| *id == IRONWOOD)
            .expect("Ironwood authorization");
        *digest = hash(b"ZTxAuthIrnJSpl_H", &bytes);
        tx.auth_from_bundles(&auth)
    }

    pub(crate) fn sighash(self, tx: &Transaction, coins: &Coins) -> [u8; 32] {
        if self.0.is_none() {
            return tx.sighash(coins);
        }
        let mut bundle = tx.signing_bundle();
        let (mut amounts, scripts, mut pq) = coins.signing_data();
        match self.0 {
            Some(SighashDropsCoins) => {
                amounts.clear();
                pq.clear();
            }
            Some(SighashNamesOldBundle) => bundle.1 = 0,
            _ => {}
        }
        tx.signature_digest(self.txid(tx), bundle, &amounts, &scripts, &pq, &[])
    }

    pub(crate) fn input_sighashes(self, tx: &Transaction, coins: &Coins) -> Vec<Option<[u8; 32]>> {
        match self.0 {
            Some(SignatureOmitsPosition) => {
                let mut contexts = tx.input_contexts(coins);
                for context in &mut contexts {
                    context.truncate(context.len() - 2);
                }
                tx.input_sighashes_with(coins, &contexts)
            }
            Some(SharedSignsAlone) => {
                // Whether they share is no effect, so the identifier stays.
                let mut tx = tx.clone();
                if let Some(bundle) = &mut tx.transparent {
                    bundle.shared = false;
                }
                tx.input_sighashes(coins)
            }
            _ => tx.input_sighashes(coins),
        }
    }
}
