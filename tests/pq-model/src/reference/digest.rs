//! The transaction identifier, the commitment to authorizing data, and the digest that the
//! proofs cover.

use super::{encode, *};

pub(crate) fn hash(domain: &[u8; 16], data: &[u8]) -> [u8; 32] {
    (blake2b_simd::Params::new().hash_length(32))
        .personal(domain)
        .hash(data)
        .as_bytes()
        .try_into()
        .expect("the hash has 32 bytes")
}

/// A domain that ends with the consensus branch.
fn branch_hash(prefix: &[u8; 12], branch: u32, data: &[u8]) -> [u8; 32] {
    let mut domain = [0; 16];
    domain[..12].copy_from_slice(prefix);
    domain[12..].copy_from_slice(&branch.to_le_bytes());
    hash(&domain, data)
}

impl Transparent {
    fn effects_digest(&self) -> [u8; 32] {
        let (mut prevouts, mut sequences, mut outputs) = (vec![], vec![], vec![]);
        for input in &self.inputs {
            prevouts.extend(input.prevout);
            sequences.extend(input.sequence.to_le_bytes());
        }
        for output in &self.outputs {
            outputs.extend(output.value.to_le_bytes());
            encode::prefixed(&mut outputs, &output.script);
        }
        let mut data = [
            hash(b"ZTxIdPrevoutHash", &prevouts),
            hash(b"ZTxIdSequencHash", &sequences),
            hash(b"ZTxIdOutputsHash", &outputs),
            hash(b"ZTxIdPqTrnspHash", &self.pq_effects()),
        ]
        .concat();
        if self.has_inputs() {
            data.extend(self.lock_time.to_le_bytes());
        }
        hash(b"ZTxIdTranspaH_v7", &data)
    }

    fn auth_digest(&self) -> [u8; 32] {
        let mut data = self.legacy_auth();
        data.extend(hash(b"ZTxAuthPqTrnHash", &self.pq_auth()));
        hash(b"ZTxAuthTransH_v7", &data)
    }
}

pub(crate) struct IronwoodEffects {
    compact: Vec<u8>,
    pub memos: Vec<u8>,
    rest: Vec<u8>,
    pub payloads: Vec<[u8; 32]>,
}

impl Ironwood {
    pub(crate) fn effects_parts(&self) -> IronwoodEffects {
        let (mut compact, mut memos, mut rest, mut payloads) = (vec![], vec![], vec![], vec![]);
        for joinsplit in &self.joinsplits {
            compact.extend(joinsplit.nullifiers.concat());
            encode::compact(&mut rest, joinsplit.nullifiers.len());
            encode::compact(&mut rest, joinsplit.outputs.len());
            rest.extend(joinsplit.balance.to_le_bytes());
            for output in &joinsplit.outputs {
                compact.extend(output.cmx);
                compact.extend(output.epk);
                compact.extend(&output.enc[..52]);
                memos.extend(&output.enc[52..564]);
                rest.extend(&output.enc[564..]);
                rest.extend(output.out);
                payloads.push(hash(b"ZTxIdIrnPaylLeaf", &output.payload));
            }
        }
        IronwoodEffects {
            compact,
            memos,
            rest,
            payloads,
        }
    }

    pub(crate) fn digest_parts(&self, parts: IronwoodEffects) -> [u8; 32] {
        let IronwoodEffects {
            compact,
            memos,
            rest,
            payloads,
        } = parts;
        let mut data = [
            hash(b"ZTxIdIrnJSplCHsh", &compact),
            hash(b"ZTxIdIrnJSplMHsh", &memos),
            hash(b"ZTxIdIrnJSplNHsh", &rest),
        ]
        .concat();
        data.extend(self.tag());
        data.extend(hash(b"ZTxIdIrnPaylList", &payloads.concat()));
        hash(b"ZTxIdIrnJSpl_Hsh", &data)
    }

    fn auth_digest(&self) -> [u8; 32] {
        let data = self.auth();
        hash(b"ZTxAuthIrnJSpl_H", &data)
    }
}

impl Transaction {
    pub(crate) fn effects_digests(&self) -> Vec<(Id, [u8; 32])> {
        let transparent = self.transparent.as_ref();
        let sapling = (self.sapling.as_ref()).map(|b| hash(b"ZTxIdIWRecovery_", &b.effects()));
        let orchard = (self.orchard.as_ref()).map(|b| hash(b"ZTxIdOrchRecHash", &b.spends()));
        (transparent
            .map(|b| (TRANSPARENT, b.effects_digest()))
            .into_iter())
        .chain(sapling.map(|digest| (SAPLING, digest)))
        .chain(orchard.map(|digest| (ORCHARD, digest)))
        .chain((self.ironwood.as_ref()).map(|b| (IRONWOOD, b.digest_parts(b.effects_parts()))))
        .collect()
    }

    pub(crate) fn auth_digests(&self) -> Vec<(Id, [u8; 32])> {
        let transparent = self.transparent.as_ref().filter(|b| b.has_inputs());
        let sapling = (self.sapling.as_ref()).map(|b| hash(b"ZAuthIWRecovery_", &b.proof));
        let orchard = (self.orchard.as_ref()).map(|b| hash(b"ZTxAuthOrchRecHs", &b.auth()));
        (transparent
            .map(|b| (TRANSPARENT, b.auth_digest()))
            .into_iter())
        .chain(sapling.map(|digest| (SAPLING, digest)))
        .chain(orchard.map(|digest| (ORCHARD, digest)))
        .chain((self.ironwood.as_ref()).map(|b| (IRONWOOD, b.auth_digest())))
        .collect()
    }

    pub fn txid(&self) -> [u8; 32] {
        self.txid_from_effects(&self.effects_digests())
    }

    pub(crate) fn txid_from_effects(&self, effects: &[(Id, [u8; 32])]) -> [u8; 32] {
        let data = [
            hash(b"ZTxIdHeadersH_v7", &self.header()),
            hash(b"ZTxIdVPDeltaHash", &self.delta_bytes()),
            hash(b"ZTxIdEffBnd_Hash", &tagged(effects)),
        ];
        branch_hash(b"ZcashTxHash_", self.branch, &data.concat())
    }

    pub fn auth_commitment(&self) -> [u8; 32] {
        self.auth_from_bundles(&self.auth_digests())
    }

    pub(crate) fn auth_from_bundles(&self, bundles: &[(Id, [u8; 32])]) -> [u8; 32] {
        let bundles = hash(b"ZTxAuthBnd__Hash", &tagged(bundles));
        branch_hash(b"ZTxAuthHash_", self.branch, &bundles)
    }

    /// What the shielded proofs cover: the transaction and the coins that it spends.
    pub fn sighash(&self, coins: &Coins) -> [u8; 32] {
        let (amounts, scripts, pq) = coins.signing_data();
        self.signature_digest(self.txid(), self.signing_bundle(), &amounts, &scripts, &pq)
    }

    pub(crate) fn signature_digest(
        &self,
        txid: [u8; 32],
        bundle: Id,
        amounts: &[u8],
        scripts: &[u8],
        pq: &[u8],
    ) -> [u8; 32] {
        let mut data = vec![0];
        data.extend(txid);
        data.extend(hash(b"ZTxTrAmountsHash", amounts));
        data.extend(hash(b"ZTxTrScriptsHash", scripts));
        data.extend(hash(b"ZTxPqSpentOutHsh", pq));
        encode::id(&mut data, bundle);
        hash(b"ZcashSigHash_v7_", &data)
    }

    pub(crate) fn signing_bundle(&self) -> Id {
        match self.kind() {
            Kind::Withdrawal => SAPLING,
            Kind::KeySwitch | Kind::Payment => IRONWOOD,
        }
    }
}

fn tagged(digests: &[(Id, [u8; 32])]) -> Vec<u8> {
    let mut out = vec![];
    for (bundle, digest) in digests {
        encode::id(&mut out, *bundle);
        out.extend(digest);
    }
    out
}

impl Coins {
    pub(crate) fn signing_data(&self) -> (Vec<u8>, Vec<u8>, Vec<u8>) {
        let (mut amounts, mut scripts, mut pq) = (vec![], vec![], vec![]);
        for coin in &self.legacy {
            amounts.extend(coin.value.to_le_bytes());
            encode::prefixed(&mut scripts, &coin.script);
        }
        for coin in &self.pq {
            encode::coin(&mut pq, coin);
        }
        (amounts, scripts, pq)
    }
}
