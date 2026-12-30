//! Experimental hybrid Ironwood receiver and account key derivation.
use blake2b_simd::Params;
use core::fmt;
use libcrux_ml_kem::mlkem1024::{self, MlKem1024KeyPair};
use orchard::keys::{FullViewingKey, Scope};
use zcash_address::unified::hybrid::{self, RECEIVER_LEN as ADDRESS_LEN};
const EK_LEN: usize = ADDRESS_LEN - hybrid::DATA_OFFSET;

fn blake2b<const L: usize>(personal: &[u8; 16], parts: &[&[u8]]) -> [u8; L] {
    let mut state = Params::new().hash_length(L).personal(personal).to_state();
    for part in parts {
        state.update(part);
    }
    let hash = state.finalize();
    hash.as_bytes().try_into().expect("the length is L")
}

/// The scope and the diversifier index of an address.
pub type AddressIndex = (Scope, u32);

/// What a sender needs to pay a wallet: an Ironwood address and an ML-KEM-1024 public key.
#[derive(Clone, PartialEq, Eq)]
pub struct PQHybridIronwood {
    ironwood: orchard::Address,
    ek: [u8; EK_LEN],
}

impl fmt::Debug for PQHybridIronwood {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("PQHybridIronwood(..)")
    }
}

impl PQHybridIronwood {
    /// The ML-KEM-1024 public key for delivery.
    pub fn encapsulation_key(&self) -> &[u8; EK_LEN] {
        &self.ek
    }

    /// The Ironwood component used for note construction.
    pub fn ironwood(&self) -> &orchard::Address {
        &self.ironwood
    }

    /// Its bytes, without the network.
    pub fn to_bytes(&self) -> [u8; ADDRESS_LEN] {
        hybrid::inline(&self.ironwood.to_raw_address_bytes(), &self.ek)
    }

    /// Reads what [`Self::to_bytes`] makes, or returns `None` if it is not an address that can be
    /// paid.
    pub fn from_bytes(raw: &[u8; ADDRESS_LEN]) -> Option<Self> {
        let (ironwood, ek) = raw.split_first_chunk()?;
        let (&scheme, ek) = ek.split_first()?;
        if scheme != hybrid::INLINE_ML_KEM_1024 {
            return None;
        }
        let ek: [u8; EK_LEN] = ek.try_into().ok()?;
        let ironwood = orchard::Address::from_raw_address_bytes(ironwood).into_option()?;
        mlkem1024::validate_public_key(&ek.into()).then_some(Self { ironwood, ek })
    }
}

/// Views every hybrid payment that an account receives and sends, and can spend none. All of it
/// comes from the account's full viewing key, so whoever has that has this too.
#[derive(Clone)]
pub struct HybridViewingKey {
    payment: FullViewingKey,
}

impl HybridViewingKey {
    /// Extends the payment full viewing key.
    pub fn new(payment: FullViewingKey) -> Self {
        Self { payment }
    }

    /// The account's viewing key for ordinary payments after a key switch, which this extends.
    pub fn payment_viewing_key(&self) -> &FullViewingKey {
        &self.payment
    }

    /// Derives the receiver and matching key pair together for scanning.
    pub fn derive(&self, at: AddressIndex) -> (PQHybridIronwood, MlKem1024KeyPair) {
        let pair = self.kem(at);
        let receiver = PQHybridIronwood {
            ironwood: self.payment.address_at(at.1, at.0),
            ek: *pair.pk(),
        };
        (receiver, pair)
    }

    /// Derives the receiver at a scope and index.
    pub fn receiver_at(&self, at: AddressIndex) -> PQHybridIronwood {
        self.derive(at).0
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
        let scope = [u8::from(scope == Scope::Internal)];
        blake2b(
            b"ZakuraIwDivKemSd",
            &[&self.root(), &scope, &index.to_le_bytes()],
        )
    }

    /// The secret of the counter that tags the account's change.
    pub fn change_key(&self) -> [u8; 32] {
        blake2b(b"ZakuraIwChgTagKy", &[&self.root()])
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::address::UnifiedAddress;
    use zcash_address::unified::{Revision, Typecode, hybrid};
    use zcash_protocol::consensus::{MAIN_NETWORK, NetworkType, TEST_NETWORK};

    #[test]
    fn hybrid_receiver_is_indivisible() {
        let sk = orchard::keys::SpendingKey::from_bytes([7; 32]).unwrap();
        let key = HybridViewingKey::new(FullViewingKey::from(&sk));
        let r = key.receiver_at((Scope::External, 1));
        assert_ne!(r, key.receiver_at((Scope::Internal, 1)));
        let ua = UnifiedAddress::from_pq_hybrid_ironwood_receiver(r.clone());
        let text = ua.encode(&MAIN_NETWORK);
        assert_eq!(
            text,
            hybrid::encode(NetworkType::Main, &r.to_bytes()).unwrap()
        );
        assert!(UnifiedAddress::decode(&TEST_NETWORK, &text).is_err());
        assert_eq!(UnifiedAddress::decode(&MAIN_NETWORK, &text).unwrap(), ua);
        assert!(ua.orchard().is_none());
        assert_eq!(ua.pq_hybrid_ironwood(), Some(&r));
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
        let mut unknown = r.to_bytes();
        unknown[43] = 1;
        assert!(PQHybridIronwood::from_bytes(&unknown).is_none());
        for raw in [&unknown[..], &unknown[..76]] {
            let text = hybrid::encode(NetworkType::Main, raw).unwrap();
            let parsed = UnifiedAddress::decode(&MAIN_NETWORK, &text).unwrap();
            assert_eq!(parsed.encode(&MAIN_NETWORK), text);
            assert_eq!(parsed.unknown(), &[(hybrid::TYPECODE, raw.to_vec())]);
            assert!(parsed.pq_hybrid_ironwood().is_none());
            assert!(parsed.orchard().is_none());
            assert!(parsed.as_understood_receivers().is_empty());
            assert_eq!(
                parsed.prune_retaining(&parsed.receiver_types()).unwrap(),
                Some(parsed)
            );
        }
        for range in [0..43, 44..ADDRESS_LEN] {
            let mut bytes = r.to_bytes();
            bytes[range].fill(255);
            assert!(
                UnifiedAddress::decode(
                    &MAIN_NETWORK,
                    &hybrid::encode(NetworkType::Main, &bytes).unwrap()
                )
                .is_err()
            );
        }
    }
}
