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
        let bundle = self.signing_bundle();
        self.signature_digest(self.txid(), bundle, &amounts, &scripts, &pq, &[])
    }

    /// What the owner of each transparent input signs, the legacy inputs first. There is one
    /// coin for each input. `None` if PQ inputs share an authorization beside a legacy
    /// input, whose coin the shared digest does not cover.
    pub fn input_sighashes(&self, coins: &Coins) -> Vec<Option<[u8; 32]>> {
        self.input_sighashes_with(coins, &self.input_contexts(coins))
    }

    /// The bytes that tell the signature of each transparent input from the others. They end
    /// with the position of the input.
    pub(crate) fn input_contexts(&self, coins: &Coins) -> Vec<Vec<u8>> {
        let Some(bundle) = &self.transparent else {
            return vec![];
        };
        let end = |context: &mut Vec<u8>, input: &Input, index: usize| {
            context.extend(input.sequence.to_le_bytes());
            context.extend((index as u16).to_le_bytes());
        };
        let legacy = bundle.inputs.iter().zip(&coins.legacy).enumerate();
        let legacy = legacy.map(|(index, (input, coin))| {
            let mut context = input.prevout.to_vec();
            context.extend(coin.value.to_le_bytes());
            encode::prefixed(&mut context, &coin.script);
            end(&mut context, input, index);
            context
        });
        let pq = bundle.pq_inputs.iter().zip(&coins.pq).enumerate();
        let pq = pq.map(|(index, (input, coin))| {
            let mut context = b"ZTxPqSigContext_".to_vec();
            context.extend(input.prevout);
            encode::coin(&mut context, coin);
            end(&mut context, input, index);
            context
        });
        legacy.chain(pq).collect()
    }

    pub(crate) fn input_sighashes_with(
        &self,
        coins: &Coins,
        contexts: &[Vec<u8>],
    ) -> Vec<Option<[u8; 32]>> {
        let Some(bundle) = &self.transparent else {
            return vec![];
        };
        let (txid, legacy) = (self.txid(), bundle.inputs.len());
        let (amounts, scripts, pq) = coins.signing_data();
        let digest = |(index, context): (usize, &Vec<u8>)| {
            if bundle.shared && index >= legacy {
                return (legacy == 0).then(|| shared_sighash(&txid, &pq));
            }
            Some(self.signature_digest(txid, TRANSPARENT, &amounts, &scripts, &pq, context))
        };
        contexts.iter().enumerate().map(digest).collect()
    }

    /// The digest of one signature or proof in `bundle`. `context` tells it from the others.
    pub(crate) fn signature_digest(
        &self,
        txid: [u8; 32],
        bundle: Id,
        amounts: &[u8],
        scripts: &[u8],
        pq: &[u8],
        context: &[u8],
    ) -> [u8; 32] {
        let mut data = vec![0];
        data.extend(txid);
        data.extend(hash(b"ZTxTrAmountsHash", amounts));
        data.extend(hash(b"ZTxTrScriptsHash", scripts));
        data.extend(hash(b"ZTxPqSpentOutHsh", pq));
        encode::id(&mut data, bundle);
        data.extend(context);
        hash(b"ZcashSigHash_v7_", &data)
    }

    pub(crate) fn signing_bundle(&self) -> Id {
        match self.kind() {
            Kind::Withdrawal => SAPLING,
            Kind::KeySwitch | Kind::Payment => IRONWOOD,
        }
    }
}

/// What the one authorization of all PQ inputs signs.
fn shared_sighash(txid: &[u8; 32], pq: &[u8]) -> [u8; 32] {
    let mut data = vec![1];
    data.extend(txid);
    data.extend(hash(b"ZTxPqSpentOutHsh", pq));
    encode::id(&mut data, TRANSPARENT);
    hash(b"ZcashSigHash_v7_", &data)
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
