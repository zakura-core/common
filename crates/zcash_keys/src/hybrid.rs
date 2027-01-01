//! Experimental hybrid Ironwood receiver and account key derivation.
//!
//! The derivation is specified in `docs/hybrid-delivery.md` of zakura-core/wallet-libraries.
//! The tests check this module against the vectors of that document.
#[cfg(any(feature = "hybrid-delivery", feature = "hybrid-tags"))]
pub mod delivery;

#[cfg(feature = "hybrid-kem")]
use crate::keys::UnifiedIncomingViewingKey;
use blake2b_simd::Params;
#[cfg(feature = "hybrid-kem")]
use core::fmt;
#[cfg(feature = "hybrid-kem")]
use libcrux_ml_kem::mlkem1024::{self, MlKem1024KeyPair};
#[cfg(feature = "hybrid-kem")]
use orchard::keys::{
    DiversifierIndex, FullViewingKey, IncomingViewingKey, PreparedIncomingViewingKey, Scope,
};
#[cfg(feature = "hybrid-kem")]
use secrecy::{ExposeSecret, Secret};
#[cfg(feature = "hybrid-kem")]
use zcash_address::unified::hybrid::{self, RECEIVER_LEN as ADDRESS_LEN};
#[cfg(feature = "hybrid-kem")]
use zcash_protocol::consensus::NetworkType;
const EK_LEN: usize = 1568;
#[cfg(feature = "hybrid-kem")]
const _: () = assert!(EK_LEN == ADDRESS_LEN - hybrid::DATA_OFFSET);

fn blake2b<const L: usize>(personal: &[u8; 16], parts: &[&[u8]]) -> [u8; L] {
    let mut state = Params::new().hash_length(L).personal(personal).to_state();
    for part in parts {
        state.update(part);
    }
    let hash = state.finalize();
    hash.as_bytes().try_into().expect("the length is L")
}

/// The scope and the diversifier index of an address.
#[cfg(feature = "hybrid-kem")]
pub type AddressIndex = (Scope, DiversifierIndex);

/// What a sender needs to pay a wallet: an Ironwood address and an ML-KEM-1024 public key.
#[cfg(feature = "hybrid-kem")]
#[derive(Clone, PartialEq, Eq)]
pub struct PQHybridIronwood {
    ironwood: orchard::Address,
    pir_discovery: bool,
    ek: [u8; EK_LEN],
}

#[cfg(feature = "hybrid-kem")]
impl fmt::Debug for PQHybridIronwood {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("PQHybridIronwood(..)")
    }
}

/// How a Unified Address can be used for hybrid delivery.
#[cfg(feature = "hybrid-kem")]
#[derive(Debug, PartialEq, Eq)]
pub enum HybridReceiver<'a> {
    /// The validated inline receiver.
    Supported(&'a PQHybridIronwood),
    /// A preserved receiver that this wallet cannot pay: its scheme is unsupported, or it
    /// does not stand alone.
    Unsupported,
    /// No hybrid receiver is present.
    Absent,
}

#[cfg(feature = "hybrid-kem")]
impl PQHybridIronwood {
    /// Encode this receiver as a Revision 2 Unified Address. The prefix is the PIR discovery
    /// one (`zpir`) if the receiver [requests tags](Self::with_pir_discovery), and the
    /// shielded-only one (`zu`) otherwise.
    pub fn encode(&self, network: NetworkType) -> alloc::string::String {
        hybrid::encode(network, &self.to_bytes(), self.pir_discovery)
            .expect("validated inline receiver")
    }

    /// Parse a payable receiver on the expected network.
    pub fn parse(network: NetworkType, text: &str) -> Option<Self> {
        let (receiver, pir_discovery) = hybrid::decode(network, text)?;
        Some(Self::from_bytes(receiver.inline_bytes()?)?.with_pir_discovery(pir_discovery))
    }

    /// The ML-KEM-1024 public key for delivery.
    pub fn encapsulation_key(&self) -> &[u8; EK_LEN] {
        &self.ek
    }

    /// The Ironwood component used for note construction.
    pub fn ironwood(&self) -> &orchard::Address {
        &self.ironwood
    }

    /// Request PIR discovery tags without changing either public key. The address then encodes
    /// with the PIR discovery prefix.
    ///
    /// The first tag that a sender writes depends only on the address, so payments to it can be
    /// linked on chain. Do not issue the same diversifier index with and without this request,
    /// because both addresses hold the same keys, which links them.
    #[must_use]
    pub fn with_pir_discovery(mut self, enabled: bool) -> Self {
        self.pir_discovery = enabled;
        self
    }

    /// Whether the sender must include a discovery tag.
    pub fn pir_discovery(&self) -> bool {
        self.pir_discovery
    }

    /// Its bytes, without the network and without the [request for tags](Self::pir_discovery),
    /// which only the prefix of an encoded address carries.
    pub fn to_bytes(&self) -> [u8; ADDRESS_LEN] {
        hybrid::inline(&self.ironwood.to_raw_address_bytes(), &self.ek)
    }

    /// Reads what [`Self::to_bytes`] makes, or returns `None` if it is not an address that can be
    /// paid. The result requests no tags.
    pub fn from_bytes(raw: &[u8; ADDRESS_LEN]) -> Option<Self> {
        let (ironwood, ek) = raw.split_first_chunk()?;
        let (&scheme, ek) = ek.split_first()?;
        if scheme != hybrid::INLINE_ML_KEM_1024 {
            return None;
        }
        let ek: [u8; EK_LEN] = ek.try_into().ok()?;
        let ironwood = orchard::Address::from_raw_address_bytes(ironwood).into_option()?;
        mlkem1024::validate_public_key(&ek.into()).then_some(Self {
            ironwood,
            ek,
            pir_discovery: false,
        })
    }
}

/// External-only viewing authority for the post-switch account. This also
/// reveals ordinary payments to its external Ironwood addresses. It contains
/// no change, outgoing recovery or nullifier key.
#[derive(Clone)]
#[cfg(feature = "hybrid-kem")]
pub struct HybridIncomingViewingKey {
    external: IncomingViewingKey,
    root: Secret<[u8; 32]>,
}

#[cfg(feature = "hybrid-kem")]
impl HybridIncomingViewingKey {
    /// Encode the secret item payload for a Revision 2 UIVK.
    pub fn to_bytes(&self) -> [u8; hybrid::IVK_LEN] {
        let mut raw = [0; hybrid::IVK_LEN];
        raw[0] = hybrid::INLINE_ML_KEM_1024;
        raw[1..65].copy_from_slice(&self.external.to_bytes());
        raw[65..].copy_from_slice(self.root.expose_secret());
        raw
    }

    /// Parse the supported scheme and validate the external Orchard IVK.
    pub fn from_bytes(raw: &[u8]) -> Option<Self> {
        let (&hybrid::INLINE_ML_KEM_1024, rest) = raw.split_first()? else {
            return None;
        };
        let (ivk, root) = rest.split_first_chunk()?;
        Some(Self {
            external: IncomingViewingKey::from_bytes(ivk).into_option()?,
            root: Secret::new(root.try_into().ok()?),
        })
    }

    /// Build a standalone incoming key for export. Treat the result as secret.
    pub fn to_uivk(&self) -> UnifiedIncomingViewingKey {
        UnifiedIncomingViewingKey::from_pq_hybrid_ironwood(self.clone())
    }

    /// The classical half of external incoming note decryption.
    pub fn prepare(&self) -> PreparedIncomingViewingKey {
        self.external.prepare()
    }

    /// Derive an external receiver with the corresponding decapsulation key.
    pub fn derive(
        &self,
        index: impl Into<DiversifierIndex>,
    ) -> (PQHybridIronwood, MlKem1024KeyPair) {
        let index = index.into();
        let pair = mlkem1024::generate_key_pair(external_seed(self.root.expose_secret(), index));
        let receiver = PQHybridIronwood {
            pir_discovery: false,
            ironwood: self.external.address_at(index),
            ek: *pair.pk(),
        };
        (receiver, pair)
    }

    /// Derive an external receiver. Coordinate issuance with the owner's scan window.
    pub fn receiver_at(&self, index: impl Into<DiversifierIndex>) -> PQHybridIronwood {
        self.derive(index).0
    }

    /// Recover an external index only when both halves of the receiver belong to this key.
    pub fn diversifier_index(&self, receiver: &PQHybridIronwood) -> Option<DiversifierIndex> {
        let index = self.external.diversifier_index(receiver.ironwood())?;
        (self
            .receiver_at(index)
            .with_pir_discovery(receiver.pir_discovery())
            == *receiver)
            .then_some(index)
    }
}

#[cfg(feature = "hybrid-kem")]
fn external_seed(root: &[u8; 32], index: DiversifierIndex) -> [u8; 64] {
    blake2b(b"ZakuraIwDivKemSd", &[root, &[0], index.as_bytes()])
}

/// Views every hybrid payment that an account receives and sends, and can spend none. All of it
/// comes from the account's full viewing key, so whoever has that has this too.
#[derive(Clone)]
#[cfg(feature = "hybrid-kem")]
pub struct HybridViewingKey {
    payment: FullViewingKey,
}

#[cfg(feature = "hybrid-kem")]
impl HybridViewingKey {
    /// Extends the payment full viewing key.
    pub fn new(payment: FullViewingKey) -> Self {
        Self { payment }
    }

    /// The account's viewing key for ordinary payments after a key switch, which this extends.
    pub fn payment_viewing_key(&self) -> &FullViewingKey {
        &self.payment
    }

    /// Prepare a scoped key for note discovery.
    pub fn prepare(&self, scope: Scope) -> PreparedIncomingViewingKey {
        PreparedIncomingViewingKey::new(&self.payment.to_ivk(scope))
    }

    /// Delegate only the external branch. The parent and change keys stay private.
    pub fn to_incoming_viewing_key(&self) -> HybridIncomingViewingKey {
        HybridIncomingViewingKey {
            external: self.payment.to_ivk(Scope::External),
            root: Secret::new(self.external_root()),
        }
    }

    /// Export a standalone external viewing key. This also reveals ordinary
    /// external Ironwood receipts. Treat the encoded key as private.
    pub fn to_uivk(&self) -> UnifiedIncomingViewingKey {
        self.to_incoming_viewing_key().to_uivk()
    }

    fn external_root(&self) -> [u8; 32] {
        blake2b(b"ZakuraIwHybExt01", &[&self.root()])
    }

    /// Derives the receiver and matching key pair together for scanning.
    pub fn derive(&self, at: AddressIndex) -> (PQHybridIronwood, MlKem1024KeyPair) {
        let pair = self.kem(at);
        let receiver = PQHybridIronwood {
            pir_discovery: false,
            ironwood: self.payment.address_at(at.1, at.0),
            ek: *pair.pk(),
        };
        (receiver, pair)
    }

    /// Derives the receiver at a scope and index.
    pub fn receiver_at(
        &self,
        index: impl Into<DiversifierIndex>,
        scope: Scope,
    ) -> PQHybridIronwood {
        self.derive((scope, index.into())).0
    }

    /// Recover the scope and index after verifying the complete receiver.
    pub fn diversifier_index(&self, receiver: &PQHybridIronwood) -> Option<AddressIndex> {
        [Scope::External, Scope::Internal]
            .into_iter()
            .find_map(|scope| {
                let index = self
                    .payment
                    .to_ivk(scope)
                    .diversifier_index(receiver.ironwood())?;
                (self
                    .receiver_at(index, scope)
                    .with_pir_discovery(receiver.pir_discovery())
                    == *receiver)
                    .then_some((scope, index))
            })
    }

    /// The root of the hybrid keys. It takes the whole viewing key, because an address tells a
    /// quantum attacker the incoming viewing key, but not the rest.
    #[cfg(feature = "test-dependencies")]
    pub fn test_root(&self) -> [u8; 32] {
        self.root()
    }

    /// Reproduces the intermediate secret for test vectors.
    #[cfg(feature = "test-dependencies")]
    pub fn test_seed(&self, at: AddressIndex) -> [u8; 64] {
        self.kem_seed(at)
    }

    fn root(&self) -> [u8; 32] {
        blake2b(b"ZakuraIwHybRoot1", &[&self.payment.to_bytes()])
    }

    /// The ML-KEM keys of an address have nothing in common with those of another.
    pub fn kem(&self, at: AddressIndex) -> MlKem1024KeyPair {
        mlkem1024::generate_key_pair(self.kem_seed(at))
    }

    fn kem_seed(&self, (scope, index): AddressIndex) -> [u8; 64] {
        match scope {
            Scope::External => external_seed(&self.external_root(), index),
            Scope::Internal => {
                blake2b(b"ZakuraIwDivKemSd", &[&self.root(), &[1], index.as_bytes()])
            }
        }
    }

    /// The secret of the counter that tags the account's change.
    pub fn change_key(&self) -> [u8; 32] {
        blake2b(b"ZakuraIwChgTagKy", &[&self.root()])
    }
}

#[cfg(all(test, feature = "hybrid-kem"))]
mod tests {
    use super::*;
    use crate::address::UnifiedAddress;
    use zcash_address::unified::{Revision, Typecode, hybrid};
    use zcash_protocol::consensus::{MAIN_NETWORK, NetworkType, TEST_NETWORK};

    /// The test vectors of the hybrid delivery specification, `docs/hybrid-delivery.md` in
    /// zakura-core/wallet-libraries. The file is a copy of `docs/hybrid-delivery-vectors.json`
    /// there, where a Python implementation that shares no code with this crate checks every
    /// value. Change the specification and its vectors first, then copy the file here.
    pub(crate) fn vectors() -> serde_json::Value {
        serde_json::from_str(include_str!("hybrid/hybrid-delivery-vectors.json")).unwrap()
    }

    /// The bytes that a vector gives in hexadecimal.
    pub(crate) fn bytes<const N: usize>(value: &serde_json::Value) -> [u8; N] {
        let bytes = hex::decode(value.as_str().unwrap()).unwrap();
        bytes.try_into().unwrap()
    }

    pub(crate) fn sha256(data: &[u8]) -> [u8; 32] {
        use sha2::Digest;
        sha2::Sha256::digest(data).into()
    }

    /// The viewing key of an account of the vectors.
    pub(crate) fn account(account: &serde_json::Value) -> HybridViewingKey {
        let payment = bytes(&account["payment_viewing_key"]);
        HybridViewingKey::new(FullViewingKey::from_bytes(&payment).unwrap())
    }

    /// The scope and index of an address of the vectors.
    pub(crate) fn address_index(address: &serde_json::Value) -> AddressIndex {
        let scope = match address["scope"].as_u64().unwrap() {
            0 => Scope::External,
            1 => Scope::Internal,
            other => panic!("unknown scope {other}"),
        };
        (
            scope,
            DiversifierIndex::from(bytes::<11>(&address["index_le"])),
        )
    }

    #[test]
    fn derivation_matches_the_specification_vectors() {
        let vectors = vectors();
        for account_vector in vectors["accounts"].as_array().unwrap() {
            let key = account(account_vector);
            assert_eq!(key.root(), bytes(&account_vector["root"]));
            assert_eq!(key.external_root(), bytes(&account_vector["external_root"]));
            assert_eq!(key.change_key(), bytes(&account_vector["change_key"]));
            let incoming = key.to_incoming_viewing_key();
            assert_eq!(incoming.to_bytes(), bytes(&account_vector["hybrid_ivk"]));
            let uivk = key.to_uivk().encode(&TEST_NETWORK).unwrap();
            assert_eq!(
                sha256(uivk.as_bytes()),
                bytes(&account_vector["uivk_text_sha256"])
            );

            let addresses = account_vector["addresses"].as_array().unwrap();
            assert_eq!(addresses.len(), 8);
            for address in addresses {
                let at = address_index(address);
                assert_eq!(key.kem_seed(at), bytes(&address["kem_seed"]));
                let (receiver, pair) = key.derive(at);
                assert_eq!(pair.pk(), receiver.encapsulation_key());
                assert_eq!(
                    receiver.ironwood().to_raw_address_bytes(),
                    bytes(&address["ironwood"])
                );
                let raw = receiver.to_bytes();
                assert_eq!(
                    u64::from(raw[hybrid::SCHEME_OFFSET]),
                    address["scheme"].as_u64().unwrap()
                );
                // The hash covers the ML-KEM public key, which the vectors do not spell out.
                assert_eq!(sha256(&raw), bytes(&address["raw_sha256"]));
                let text = receiver.encode(NetworkType::Test);
                assert_eq!(sha256(text.as_bytes()), bytes(&address["text_sha256"]));
                let tagged = receiver.clone().with_pir_discovery(true);
                assert_eq!(tagged.to_bytes(), raw);
                let text = tagged.encode(NetworkType::Test);
                assert_eq!(sha256(text.as_bytes()), bytes(&address["pir_text_sha256"]));
                if at.0 == Scope::External {
                    assert_eq!(incoming.receiver_at(at.1), receiver);
                }
            }
        }

        // A receiver of a scheme that this crate does not know keeps its bytes and its text.
        let first = account(&vectors["accounts"][0])
            .receiver_at(0u32, Scope::External)
            .to_bytes();
        for case in vectors["unknown_schemes"].as_array().unwrap() {
            let data_len = usize::try_from(case["data_len"].as_u64().unwrap()).unwrap();
            let mut raw = first[..hybrid::DATA_OFFSET + data_len].to_vec();
            raw[hybrid::SCHEME_OFFSET] = u8::try_from(case["scheme"].as_u64().unwrap()).unwrap();
            assert_eq!(sha256(&raw), bytes(&case["raw_sha256"]));
            let text = hybrid::encode(NetworkType::Test, &raw, false).unwrap();
            assert_eq!(sha256(text.as_bytes()), bytes(&case["text_sha256"]));
        }
    }

    #[test]
    fn hybrid_receiver_requirements_agree_with_address_generation() {
        use crate::keys::{
            ReceiverRequirement::{Omit, Require},
            ReceiverRequirements, UnifiedAddressRequest as Request,
        };
        let sk = orchard::keys::SpendingKey::from_bytes([7; 32]).unwrap();
        let full = HybridViewingKey::new(FullViewingKey::from(&sk));
        let key = full.to_uivk();
        let index = DiversifierIndex::from(1u64 << 40);
        let expected = full.receiver_at(index, Scope::External);
        let hybrid = key.to_receiver_requirements().unwrap();
        let ordinary = UnifiedIncomingViewingKey::new(
            #[cfg(feature = "transparent-inputs")]
            None,
            #[cfg(feature = "sapling")]
            None,
            Some(full.payment_viewing_key().to_ivk(Scope::External)),
            vec![],
            None,
            None,
            vec![],
        );
        assert!(
            ordinary
                .address(index, Request::PQ_HYBRID_IRONWOOD)
                .is_err()
        );
        assert!(
            ordinary
                .address(index, Request::SHIELDED)
                .unwrap()
                .orchard()
                .is_some()
        );
        for request in [
            Request::AllAvailableKeys,
            Request::PQ_HYBRID_IRONWOOD,
            Request::ALLOW_ALL,
            Request::SHIELDED,
            Request::Custom(hybrid),
        ] {
            let req = key.receiver_requirements(request).unwrap();
            assert_eq!(req.pq_hybrid_ironwood(), Require);
            assert_eq!(
                (req.orchard(), req.sapling(), req.p2pkh()),
                (Omit, Omit, Omit)
            );
            let address = key.address(index, request).unwrap();
            assert_eq!(address.pq_hybrid_ironwood(), Some(&expected));
        }
        for req in [
            ReceiverRequirements::ORCHARD,
            ReceiverRequirements::TRANSPARENT_ONLY,
        ] {
            assert!(req.intersect(&hybrid).is_err());
            assert!(key.receiver_requirements(Request::Custom(req)).is_err());
            assert!(key.address(index, Request::Custom(req)).is_err());
        }
    }

    #[test]
    fn a_hybrid_uivk_delegates_the_external_branch() {
        use crate::keys::UnifiedAddressRequest;
        use zcash_address::unified::{Encoding, Ivk, Uitem, Uivk};
        let sk = orchard::keys::SpendingKey::from_bytes([7; 32]).unwrap();
        let full = HybridViewingKey::new(FullViewingKey::from(&sk));
        let incoming = full.to_incoming_viewing_key();
        let uivk = full.to_uivk();
        assert_eq!(uivk, incoming.to_uivk());
        let encoded = uivk.encode(&MAIN_NETWORK).unwrap();
        assert!(uivk.encode_revision(&MAIN_NETWORK, Revision::R0).is_err());
        assert!(UnifiedIncomingViewingKey::decode(&TEST_NETWORK, &encoded).is_err());
        let parsed = UnifiedIncomingViewingKey::decode(&MAIN_NETWORK, &encoded).unwrap();
        assert_eq!(parsed, uivk);
        assert!(parsed.orchard().is_none());
        assert_eq!(parsed.encode(&MAIN_NETWORK).unwrap(), encoded);
        for n in [
            0u128,
            1,
            300,
            (1 << 32) - 1,
            1 << 32,
            1 << 64,
            (1 << 88) - 1,
        ] {
            let index = DiversifierIndex::try_from(n).unwrap();
            let addr = parsed
                .address(index, UnifiedAddressRequest::AllAvailableKeys)
                .unwrap();
            let actual = addr.pq_hybrid_ironwood().unwrap();
            assert_eq!(actual, &full.receiver_at(index, Scope::External));
            assert_eq!(
                parsed.decrypt_diversifiers(&addr),
                [index].into_iter().collect()
            );
            assert_eq!(
                full.diversifier_index(actual),
                Some((Scope::External, index))
            );
            let change = full.receiver_at(index, Scope::Internal);
            assert_eq!(
                full.diversifier_index(&change),
                Some((Scope::Internal, index))
            );
            assert_eq!(incoming.diversifier_index(&change), None);
        }
        let mut mixed = incoming.receiver_at(0u32);
        mixed.ek = incoming.receiver_at(1u64 << 32).ek;
        assert_eq!(incoming.diversifier_index(&mixed), None);
        assert_eq!(full.diversifier_index(&mixed), None);
        let item = |data| {
            Uitem::Data(Ivk::Unknown {
                typecode: hybrid::TYPECODE,
                data,
            })
        };
        for n in [0, 1, 96, 98] {
            assert!(Uivk::try_from_items(Revision::R2, vec![item(vec![0; n])]).is_err());
        }
        let key = |data| {
            Uivk::try_from_items(Revision::R2, vec![item(data)])
                .unwrap()
                .encode(&NetworkType::Main)
        };
        assert!(UnifiedIncomingViewingKey::decode(&MAIN_NETWORK, &key(vec![0; 97])).is_err());
        // Keep the opaque item large enough for the ZIP 316 padding and F4Jumble.
        let future = key(vec![255; 33]);
        let other = UnifiedIncomingViewingKey::decode(&MAIN_NETWORK, &future).unwrap();
        assert!(other.pq_hybrid_ironwood().is_none());
        assert_eq!(other.encode(&MAIN_NETWORK).unwrap(), future);
        // Beside another key the hybrid item stays opaque, and the other key stays usable.
        let orchard = full.payment_viewing_key().to_ivk(Scope::External);
        let beside = Uivk::try_from_items(
            Revision::R2,
            vec![
                item(incoming.to_bytes().to_vec()),
                Uitem::Data(Ivk::Orchard(orchard.to_bytes())),
            ],
        )
        .unwrap()
        .encode(&NetworkType::Main);
        let parsed = UnifiedIncomingViewingKey::decode(&MAIN_NETWORK, &beside).unwrap();
        assert!(parsed.pq_hybrid_ironwood().is_none());
        assert!(parsed.orchard().is_some());
        assert_eq!(
            parsed.encode_revision(&MAIN_NETWORK, Revision::R2).unwrap(),
            beside
        );
    }

    #[test]
    fn a_request_for_tags_survives_every_address_conversion() {
        use crate::address::Address;
        use zcash_address::ZcashAddress;
        let sk = orchard::keys::SpendingKey::from_bytes([7; 32]).unwrap();
        let key = HybridViewingKey::new(FullViewingKey::from(&sk));
        let plain = key.receiver_at(1u32, Scope::External);
        let tagged = plain.clone().with_pir_discovery(true);
        for (receiver, prefix) in [(&plain, "zu1"), (&tagged, "zpir1")] {
            let text = receiver.encode(NetworkType::Main);
            assert!(text.starts_with(prefix));
            let ua = UnifiedAddress::from_pq_hybrid_ironwood_receiver(receiver.clone());
            assert_eq!(ua.encode(&MAIN_NETWORK), text);
            assert_eq!(
                ua.encode_revision(&MAIN_NETWORK, Revision::R2).unwrap(),
                text
            );
            assert!(ua.encode_revision(&MAIN_NETWORK, Revision::R0).is_err());

            let parsed = UnifiedAddress::decode(&MAIN_NETWORK, &text).unwrap();
            assert_eq!(parsed, ua);
            assert_eq!(parsed.pq_hybrid_ironwood(), Some(receiver));
            assert_eq!(parsed.encode(&MAIN_NETWORK), text);
            assert_eq!(
                parsed.prune_retaining(&parsed.receiver_types()).unwrap(),
                Some(ua.clone())
            );
            assert_eq!(
                parsed.as_understood_receivers()[0]
                    .to_zcash_address_revision(NetworkType::Main, Revision::R2)
                    .encode(),
                text
            );

            let address = Address::decode(&MAIN_NETWORK, &text).unwrap();
            assert_eq!(address, Address::from(ua));
            assert_eq!(address.encode(&MAIN_NETWORK), text);
            assert_eq!(
                ZcashAddress::try_from_encoded(&text).unwrap().encode(),
                text
            );
        }
        // Both forms pay the same keys, so each counts as the same receiver.
        let plain_ua = UnifiedAddress::from_pq_hybrid_ironwood_receiver(plain.clone());
        assert!(plain_ua.as_understood_receivers()[0].corresponds(
            &ZcashAddress::try_from_encoded(&tagged.encode(NetworkType::Main)).unwrap()
        ));
        // The bytes of a receiver do not say whether it requests tags.
        assert_eq!(
            PQHybridIronwood::from_bytes(&tagged.to_bytes()),
            Some(plain)
        );
    }

    #[test]
    fn hybrid_receiver_is_indivisible() {
        let sk = orchard::keys::SpendingKey::from_bytes([7; 32]).unwrap();
        let key = HybridViewingKey::new(FullViewingKey::from(&sk));
        let r = key.receiver_at(1u32, Scope::External);
        assert_ne!(r, key.receiver_at(1u32, Scope::Internal));
        let ua = UnifiedAddress::from_pq_hybrid_ironwood_receiver(r.clone());
        let text = ua.encode(&MAIN_NETWORK);
        assert_eq!(
            text,
            hybrid::encode(NetworkType::Main, &r.to_bytes(), false).unwrap()
        );
        assert!(UnifiedAddress::decode(&TEST_NETWORK, &text).is_err());
        assert_eq!(UnifiedAddress::decode(&MAIN_NETWORK, &text).unwrap(), ua);
        assert!(ua.orchard().is_none());
        assert_eq!(ua.pq_hybrid_ironwood(), Some(&r));
        assert_eq!(ua.hybrid_receiver(), HybridReceiver::Supported(&r));
        assert_eq!(r.encode(NetworkType::Main), text);
        assert_eq!(
            PQHybridIronwood::parse(NetworkType::Main, &text).as_ref(),
            Some(&r)
        );
        assert!(PQHybridIronwood::parse(NetworkType::Test, &text).is_none());
        assert_eq!(ua.receiver_types(), [Typecode::PQ_HYBRID_IRONWOOD]);
        assert!(ua.encode_revision(&MAIN_NETWORK, Revision::R0).is_err());
        assert!(ua.prune_retaining(&[Typecode::ORCHARD]).unwrap().is_none());
        assert_eq!(
            ua.prune_retaining(&ua.receiver_types()).unwrap().as_ref(),
            Some(&ua)
        );
        assert!(
            ua.as_understood_receivers()[0].corresponds(&ua.to_zcash_address(NetworkType::Main))
        );
        assert!(!r.pir_discovery());
        let tagged = r.clone().with_pir_discovery(true);
        assert_ne!(tagged, r);
        assert_eq!(tagged.to_bytes(), r.to_bytes());
        assert_eq!(
            key.diversifier_index(&tagged),
            Some((Scope::External, 1u32.into()))
        );
        assert_eq!(
            key.to_incoming_viewing_key().diversifier_index(&tagged),
            Some(1u32.into())
        );
        assert_eq!(
            PQHybridIronwood::parse(NetworkType::Main, &tagged.encode(NetworkType::Main)),
            Some(tagged)
        );
        let mut unknown = r.to_bytes();
        unknown[43] = 1;
        assert!(PQHybridIronwood::from_bytes(&unknown).is_none());
        for (raw, pir) in [
            (&unknown[..], false),
            (&unknown[..76], false),
            (&unknown[..], true),
            (&unknown[..76], true),
        ] {
            let text = hybrid::encode(NetworkType::Main, raw, pir).unwrap();
            assert!(text.starts_with(if pir { "zpir1" } else { "zu1" }));
            let parsed = UnifiedAddress::decode(&MAIN_NETWORK, &text).unwrap();
            assert_eq!(parsed.encode(&MAIN_NETWORK), text);
            assert_eq!(parsed.unknown(), &[(hybrid::TYPECODE, raw.to_vec())]);
            assert!(parsed.pq_hybrid_ironwood().is_none());
            assert_eq!(parsed.hybrid_receiver(), HybridReceiver::Unsupported);
            assert!(PQHybridIronwood::parse(NetworkType::Main, &text).is_none());
            assert!(parsed.orchard().is_none());
            assert!(parsed.as_understood_receivers().is_empty());
            assert_eq!(
                parsed.prune_retaining(&parsed.receiver_types()).unwrap(),
                Some(parsed)
            );
        }
        // Beside an Orchard receiver the hybrid item stays opaque, and Orchard stays payable.
        {
            use zcash_address::unified::{self, Encoding as _, Uitem};
            let items = vec![
                Uitem::Data(unified::Receiver::Orchard(
                    r.ironwood().to_raw_address_bytes(),
                )),
                Uitem::Data(unified::Receiver::Unknown {
                    typecode: hybrid::TYPECODE,
                    data: r.to_bytes().to_vec(),
                }),
            ];
            let text = unified::Address::try_from_items(Revision::R2, items)
                .unwrap()
                .encode(&NetworkType::Main);
            let parsed = UnifiedAddress::decode(&MAIN_NETWORK, &text).unwrap();
            assert_eq!(parsed.orchard(), Some(r.ironwood()));
            assert!(parsed.pq_hybrid_ironwood().is_none());
            assert_eq!(parsed.hybrid_receiver(), HybridReceiver::Unsupported);
            assert_eq!(
                parsed.encode_revision(&MAIN_NETWORK, Revision::R2).unwrap(),
                text
            );
        }
        for range in [0..43, hybrid::DATA_OFFSET..ADDRESS_LEN] {
            let mut bytes = r.to_bytes();
            bytes[range].fill(255);
            assert!(
                UnifiedAddress::decode(
                    &MAIN_NETWORK,
                    &hybrid::encode(NetworkType::Main, &bytes, false).unwrap()
                )
                .is_err()
            );
        }
    }
}
