//! Experimental Ironwood v7 delivery on regtest only. This combination and
//! receiver encoding are not a protocol standard. No production key storage.
use crate::{
    Action, Address, Note,
    keys::{OutgoingViewingKey, PreparedIncomingViewingKey},
    note::TransmittedNoteCiphertext,
    note_encryption::IronwoodDomain as D,
    value::ValueCommitment,
};
use alloc::{boxed::Box, vec::Vec};
use blake2b_simd::Params;
use chacha20poly1305::{ChaCha20Poly1305, KeyInit, Nonce, aead::Aead};
use libcrux_ml_kem::{ENCAPS_SEED_SIZE, KEY_GENERATION_SEED_SIZE, mlkem1024 as kem};
use zcash_note_encryption::{Domain, EphemeralKeyBytes, NotePlaintextBytes, OutPlaintextBytes};
use zeroize::{Zeroize, Zeroizing};

const CT: usize = crate::bundle::opaque_payloads::OPAQUE_PAYLOAD_LEN;
const SUITE: &[u8] = b"Regtest-Ironwood-ML-KEM-1024-v1";
type Secret = Zeroizing<[u8; 32]>;
type Received = (Note, Address, [u8; 512]);

fn coins<const N: usize>() -> Zeroizing<[u8; N]> {
    let mut buf = Zeroizing::new([0; N]);
    rand::fill(buf.as_mut_slice());
    buf
}

/// Regtest account. Both scopes and all diversifier indices share the KEM key.
/// The ordinary Orchard account at this index is independent.
pub fn account(seed: &[u8], index: u32) -> Option<(crate::keys::SpendingKey, IncomingKey)> {
    use ::zip32::{
        ChildIndex,
        registered::{PathElement, SecretKey},
    };
    if index >= 1 << 31 {
        return None;
    }
    let root = SecretKey::from_subpath(
        SUITE,
        seed,
        u16::MAX,
        &[
            PathElement::new(ChildIndex::hardened(1), b"regtest"),
            PathElement::new(ChildIndex::hardened(index), b"account"),
        ],
    )
    .ok()?;
    let sk = Option::from(crate::keys::SpendingKey::from_bytes(*root.data()))?;
    let entropy =
        Zeroizing::new(root.derive_child_cryptovalue(ChildIndex::hardened(0), b"ML-KEM-1024"));
    let (private, public) = kem::generate_key_pair(*entropy).into_parts();
    Some((sk, IncomingKey { private, public }))
}

/// Private trial decryption key for one regtest account.
pub struct IncomingKey {
    private: kem::MlKem1024PrivateKey,
    public: kem::MlKem1024PublicKey,
}
impl core::fmt::Debug for IncomingKey {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("IncomingKey(..)")
    }
}
impl Drop for IncomingKey {
    fn drop(&mut self) {
        self.private[0..].zeroize();
    }
}
impl IncomingKey {
    /// Draws independent ML-KEM key generation randomness.
    fn generate() -> Self {
        let (private, public) =
            kem::generate_key_pair(*coins::<KEY_GENERATION_SEED_SIZE>()).into_parts();
        Self { private, public }
    }

    /// Experimental raw receiver. Its type must be authenticated by the caller.
    pub fn receiver(&self, address: Address) -> Vec<u8> {
        let mut raw = alloc::vec![1];
        raw.extend_from_slice(&address.to_raw_address_bytes());
        raw.extend_from_slice(self.public.as_slice());
        raw
    }

    /// Try the hybrid path only. Legacy receivers use stock Ironwood trial decryption.
    pub fn decrypt<T>(
        &self,
        ivk: &PreparedIncomingViewingKey,
        action: &Action<T>,
        payload: &[u8],
    ) -> Option<Received> {
        let enc = action.encrypted_note();
        let epk = EphemeralKeyBytes(enc.epk_bytes);
        let ec = D::kdf(D::ka_agree_dec(ivk, &D::prepare_epk(D::epk(&epk)?)), &epk);
        let ct: &[u8; CT] = payload.try_into().ok()?;
        let ciphertext = kem::MlKem1024Ciphertext::try_from(&ct[..1568]).ok()?;
        let ss = Zeroizing::new(kem::decapsulate(&self.private, &ciphertext));
        let key = hybrid_key(
            ec.as_bytes(),
            &ss,
            self.public.as_slice(),
            &epk,
            &action.cmx().to_bytes(),
            ct,
        );
        let plain = plaintext(&key, enc)?;
        let domain = D::for_action(action);
        let (note, addr) = domain.parse_note_plaintext_without_memo_ivk(ivk, &plain.0)?;
        validate(action, note, addr, domain.extract_memo(&plain))
    }
}

/// A validated destination. Malformed hybrid receivers cannot fall back to EC.
#[derive(Debug)]
pub struct Receiver {
    address: Address,
    ek: Box<[u8; 1568]>,
}
impl Receiver {
    /// Parses the full EC address and canonical ML-KEM public key.
    pub fn hybrid(raw: &[u8]) -> Option<Self> {
        let (addr, ek) = raw.strip_prefix(&[1])?.split_at_checked(43)?;
        let address = Option::from(Address::from_raw_address_bytes(addr.try_into().ok()?))?;
        let public = kem::MlKem1024PublicKey::try_from(ek).ok()?;
        kem::validate_public_key(&public).then(|| Self {
            address,
            ek: Box::new(*public.as_slice()),
        })
    }
    /// The Ironwood payment address bound to this receiver.
    pub fn address(&self) -> Address {
        self.address
    }

    pub(crate) fn prepare(&self) -> Prepared {
        let public =
            kem::MlKem1024PublicKey::try_from(self.ek.as_slice()).expect("validated receiver");
        let (ciphertext, ss) = kem::encapsulate(&public, *coins::<ENCAPS_SEED_SIZE>());
        Prepared {
            ek: self.ek.clone(),
            ss: Zeroizing::new(ss),
            payload: padded(ciphertext.as_slice()),
        }
    }
}
fn padded(ciphertext: &[u8; 1568]) -> [u8; CT] {
    let mut bytes = [0; CT];
    bytes[..1568].copy_from_slice(ciphertext);
    rand::fill(&mut bytes[1568..]);
    bytes
}
pub(crate) struct Prepared {
    ek: Box<[u8; 1568]>,
    ss: Secret,
    pub(crate) payload: [u8; CT],
}
impl core::fmt::Debug for Prepared {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("Prepared(..)")
    }
}
impl Prepared {
    pub(crate) fn encrypt(
        &self,
        note: &Note,
        memo: &[u8; 512],
        ovk: &OutgoingViewingKey,
        cv: &ValueCommitment,
    ) -> TransmittedNoteCiphertext {
        let ct = &self.payload;
        let esk = D::derive_esk(note).expect("Ironwood derives esk from the note");
        let epk = D::epk_bytes(&D::ka_derive_public(note, &esk));
        let ec = D::kdf(D::ka_agree_enc(&esk, &D::get_pk_d(note)), &epk);
        let cmx = D::cmstar(note).to_bytes();
        let key = hybrid_key(ec.as_bytes(), &self.ss, &self.ek, &epk, &cmx, ct);
        let out_key = outgoing_key(ovk, cv, &cmx, &epk, ct);
        // Keep the outgoing field at 80 bytes. The OVK holder can recover the
        // note key without learning the recipient's ML-KEM private key.
        let mut out = Zeroizing::new([0; 64]);
        out[..32].copy_from_slice(&note.recipient().to_raw_address_bytes()[11..]);
        out[32..].copy_from_slice(&*key);
        TransmittedNoteCiphertext {
            epk_bytes: epk.0,
            enc_ciphertext: seal(&key, &D::note_plaintext_bytes(note, memo).0),
            out_ciphertext: seal(&out_key, &*out),
        }
    }
}

pub(crate) fn dummy() -> [u8; CT] {
    let key = IncomingKey::generate();
    let (ct, ss) = kem::encapsulate(&key.public, *coins::<ENCAPS_SEED_SIZE>());
    drop(Zeroizing::new(ss));
    padded(ct.as_slice())
}

fn plaintext(key: &[u8; 32], enc: &TransmittedNoteCiphertext) -> Option<NotePlaintextBytes> {
    let plain = open(key, &enc.enc_ciphertext)?;
    Some(NotePlaintextBytes(plain.as_slice().try_into().ok()?))
}

fn validate<T>(action: &Action<T>, note: Note, addr: Address, memo: [u8; 512]) -> Option<Received> {
    let epk = D::ka_derive_public(&note, &D::derive_esk(&note)?);
    (D::cmstar(&note) == *action.cmx() && D::epk_bytes(&epk).0 == action.encrypted_note().epk_bytes)
        .then_some((note, addr, memo))
}

/// Recover a hybrid output with the sender's outgoing viewing key.
pub fn recover<T>(
    ovk: &OutgoingViewingKey,
    action: &Action<T>,
    payload: &[u8],
) -> Option<Received> {
    let enc = action.encrypted_note();
    let key = outgoing_key(
        ovk,
        action.cv_net(),
        &action.cmx().to_bytes(),
        &EphemeralKeyBytes(enc.epk_bytes),
        payload.try_into().ok()?,
    );
    let out = open(&*key, &enc.out_ciphertext)?;
    let pk = D::extract_pk_d(&OutPlaintextBytes(out.as_slice().try_into().ok()?))?;
    let plain = plaintext(out[32..].try_into().ok()?, enc)?;
    let domain = D::for_action(action);
    let (note, addr) = domain.parse_note_plaintext_without_memo_ovk(&pk, &plain)?;
    validate(action, note, addr, domain.extract_memo(&plain))
}

// Each caller supplies a distinct 16-byte personalization and fixed-width fields.
// Request a 32-byte BLAKE2b digest directly instead of truncating a 64-byte digest.
fn hash(personal: &[u8; 16], fields: &[&[u8]]) -> Secret {
    let mut state = Params::new().hash_length(32).personal(personal).to_state();
    for field in fields {
        state.update(field);
    }
    let mut digest = Zeroizing::new([0; 32]);
    digest.copy_from_slice(state.finalize().as_bytes());
    digest
}

fn public_key_hash(ek: &[u8; 1568]) -> Secret {
    hash(b"Zcash_IW_KemPub3", &[ek])
}

fn hybrid_key(
    ec: &[u8],
    ss: &Secret,
    ek: &[u8; 1568],
    epk: &EphemeralKeyBytes,
    cmx: &[u8; 32],
    ct: &[u8; CT],
) -> Secret {
    hash(
        b"Zcash_IW_Hybrid3",
        &[ec, &**ss, SUITE, &*public_key_hash(ek), &epk.0, cmx, ct],
    )
}

fn recovery_key(ock: &[u8; 32], ct: &[u8; CT]) -> Secret {
    hash(b"Zcash_IW_OutKey3", &[ock, SUITE, ct])
}

fn outgoing_key(
    ovk: &OutgoingViewingKey,
    cv: &ValueCommitment,
    cmx: &[u8; 32],
    epk: &EphemeralKeyBytes,
    ct: &[u8; CT],
) -> Secret {
    let ock = D::derive_ock(ovk, cv, cmx, epk);
    recovery_key(&ock.0, ct)
}

// Like native note encryption, every key encrypts one message with nonce zero.
fn seal<const N: usize>(key: &Secret, plaintext: &[u8]) -> [u8; N] {
    ChaCha20Poly1305::new((&**key).into())
        .encrypt(&Nonce::default(), plaintext)
        .expect("fixed plaintext length")
        .try_into()
        .expect("fixed ciphertext length")
}

fn open(key: &[u8], ct: &[u8]) -> Option<Zeroizing<Vec<u8>>> {
    ChaCha20Poly1305::new_from_slice(key)
        .ok()?
        .decrypt(&Nonce::default(), ct)
        .ok()
        .map(Zeroizing::new)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::keys::{Diversifier, FullViewingKey, Scope, SpendingKey};

    #[test]
    fn restored_account_reproduces_only_its_own_receiver() {
        fn receiver(seed: &[u8], index: u32) -> Vec<u8> {
            let (sk, kem) = account(seed, index).unwrap();
            kem.receiver(FullViewingKey::from(&sk).address_at(0u32, Scope::External))
        }
        let first = receiver(&[3; 32], 0);
        assert_eq!(first, receiver(&[3; 32], 0));
        assert_ne!(first, receiver(&[3; 32], 1));
        assert_ne!(first, receiver(&[4; 32], 0));
        assert!(account(&[3; 31], 0).is_none());
        assert!(account(&[3; 32], 1 << 31).is_none());
    }

    #[test]
    fn hybrid_receiver_rejects_truncation_and_noncanonical_coefficients() {
        let sk = SpendingKey::random(&mut rand::rng());
        let addr =
            FullViewingKey::from(&sk).address(Diversifier::from_bytes([0; 11]), Scope::External);
        let mut raw = IncomingKey::generate().receiver(addr);
        assert_eq!(raw.len(), 1612);
        assert_eq!(Receiver::hybrid(&raw).unwrap().address(), addr);
        for n in [0, 42, 43, 1611] {
            assert!(Receiver::hybrid(&raw[..n]).is_none());
        }
        raw[44..47].fill(0xff);
        assert!(Receiver::hybrid(&raw).is_none());
    }

    #[test]
    fn hybrid_derivations_match_independent_blake2b_vectors() {
        // Python hashlib.blake2b with digest_size=32 and each 16-byte person value.
        let seq = |start: u8| core::array::from_fn::<_, 32, _>(|i| start + i as u8);
        let ek = [17; 1568];
        let ct = [42; CT];
        assert_eq!(
            hex::encode(*public_key_hash(&ek)),
            "aea7955871b558935f25b641849ad9a40310248aa356976d8b487447a42e1297"
        );
        let key = hybrid_key(
            &seq(0),
            &Zeroizing::new(seq(32)),
            &ek,
            &EphemeralKeyBytes(seq(96)),
            &seq(128),
            &ct,
        );
        assert_eq!(
            hex::encode(*key),
            "5a3ae9c23ddb1c244d67dad1982b76657433de4705e5b7f22f24c7ae4981b797"
        );
        assert_eq!(
            hex::encode(*recovery_key(&seq(0), &ct)),
            "650b43997b673d432250f7b92dc7dd79e6d328a46c2811dc1af60443145c89ab"
        );
    }

    #[test]
    fn changing_the_last_ciphertext_byte_invalidates_both_openings() {
        let derive = |ct: &[u8; CT]| {
            let ec = [1; 32];
            (
                hybrid_key(
                    &ec,
                    &Zeroizing::new([2; 32]),
                    &[3; 1568],
                    &EphemeralKeyBytes([4; 32]),
                    &[5; 32],
                    ct,
                ),
                recovery_key(&ec, ct),
            )
        };
        let mut ct = [0; CT];
        let (note, recovery) = derive(&ct);
        ct[CT - 1] ^= 1;
        let (other_note, other_recovery) = derive(&ct);
        for (key, wrong) in [(note, other_note), (recovery, other_recovery)] {
            let encrypted: [u8; 17] = seal(&key, &[7]);
            assert!(open(&*key, &encrypted).is_some());
            assert!(open(&*wrong, &encrypted).is_none());
        }
    }
}
