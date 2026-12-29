use std::fs;
use std::path::Path;

use zcash_address::{
    ZcashAddress,
    unified::{
        self, Encoding, Fvk, Ivk, PQ_FORMAT_0_TYPECODE, PQ_RECEIVER_BYTES, PqReceiver, PqScheme,
        Receiver, Revision, Uitem, pq_lookup,
    },
};
use zcash_protocol::consensus::NetworkType;

const P2PKH: &str = "t1Hsc1LR8yKnbbe3twRp88p6vFfC5t7DLbs";
const SAPLING: &str =
    "zs1z7rejlpsa98s2rrrfkwmaxu53e4ue0ulcrw0h4x5g8jl04tak0d3mm47vdtahatqrlkngh9slya";
const TEX: &str = "tex1s2rt77ggv6q989lr49rkgzmh5slsksa9khdgte";
const R0_UA: &str = "u1qpatys4zruk99pg59gcscrt7y6akvl9vrhcfyhm9yxvxz7h87q6n8cgrzzpe9zru68uq39uhmlpp5uefxu0su5uqyqfe5zp3tycn0ecl";
const R2_PQ_UA: &str =
    "tu1yweadkt6xp0s309relwhm44njehv35xdy64edhdmt9kwezxzyl3ecd6xnr3tapsgwqfv8u3j4dserc6h8ctuvh58";

#[test]
fn valid_and_invalid_addresses_and_containers() {
    // Positive checks: standard encodings round-trip cleanly.
    for addr_str in [P2PKH, SAPLING, TEX, R0_UA, R2_PQ_UA] {
        let addr = ZcashAddress::try_from_encoded(addr_str).expect("valid address");
        let re = addr.encode();
        assert_eq!(ZcashAddress::try_from_encoded(&re), Ok(addr));
        zakura_address_fuzz::check_decode_string(addr_str);
    }

    // Revision 2 `zu` (shielded-only) UA.
    let zu = unified::Address::try_from_items(
        Revision::R2,
        vec![Uitem::Data(Receiver::Orchard([3; 43]))],
    )
    .unwrap();
    let zu_str = zu.encode(&NetworkType::Main);
    assert!(zu_str.starts_with("zu1"));
    assert_eq!(
        unified::Address::decode(&zu_str),
        Ok((NetworkType::Main, Revision::R2, zu.clone()))
    );
    assert_eq!(
        unified::Address::decode(&zu_str.to_ascii_uppercase()),
        Ok((NetworkType::Main, Revision::R2, zu))
    );

    // Revision 0 and Revision 2 UFVKs.
    let r0_ufvk =
        unified::Ufvk::try_from_items(Revision::R0, vec![Uitem::Data(Fvk::Orchard([2; 96]))])
            .unwrap();
    let r0_ufvk_str = r0_ufvk.encode(&NetworkType::Main);
    assert_eq!(
        unified::Ufvk::decode(&r0_ufvk_str),
        Ok((NetworkType::Main, Revision::R0, r0_ufvk))
    );

    let r2_ufvk =
        unified::Ufvk::try_from_items(Revision::R2, vec![Uitem::Data(Fvk::P2pkh([1; 65]))])
            .unwrap();
    let r2_ufvk_str = r2_ufvk.encode(&NetworkType::Main);
    assert_eq!(
        unified::Ufvk::decode(&r2_ufvk_str),
        Ok((NetworkType::Main, Revision::R2, r2_ufvk.clone()))
    );

    // Revision 2 UIVK carrying a post-quantum transparent receiver list.
    let mut pq_bytes = vec![PqScheme::Bonsai.byte()];
    pq_bytes.extend_from_slice(&[7; 32]);
    assert_eq!(pq_bytes.len(), PQ_RECEIVER_BYTES);
    let r2_uivk = unified::Uivk::try_from_items(
        Revision::R2,
        vec![Uitem::Data(Ivk::Unknown {
            typecode: PQ_FORMAT_0_TYPECODE,
            data: pq_bytes,
        })],
    )
    .unwrap();
    let r2_uivk_str = r2_uivk.encode(&NetworkType::Main);
    assert_eq!(
        unified::Uivk::decode(&r2_uivk_str),
        Ok((NetworkType::Main, Revision::R2, r2_uivk.clone()))
    );

    // Negative checks: mixed case rejected for Revision 2 UA, UFVK, and UIVK.
    for s in [R2_PQ_UA, &zu_str, &r2_ufvk_str, &r2_uivk_str] {
        let mut mixed = s.to_ascii_uppercase();
        mixed.replace_range(..1, &s[..1]);
        assert!(unified::Address::decode(&mixed).is_err());
        assert!(unified::Ufvk::decode(&mixed).is_err());
        assert!(unified::Uivk::decode(&mixed).is_err());
    }

    // Invalid Bech32m padding bits (extra 'q' group) rejected for R2.
    let mut extra_group = R2_PQ_UA.to_string();
    extra_group.push('q');
    assert!(unified::Address::decode(&extra_group).is_err());
    assert!(pq_lookup::parse(&extra_group, NetworkType::Main).is_err());

    // PQ item in UFVK rejected.
    let pq_ufvk = unified::Ufvk::try_from_items(
        Revision::R2,
        vec![Uitem::Data(Fvk::Unknown {
            typecode: PQ_FORMAT_0_TYPECODE,
            data: vec![1; PQ_RECEIVER_BYTES],
        })],
    );
    assert!(pq_ufvk.is_err());

    // Cross-network lookup rejected.
    assert!(pq_lookup::parse(R2_PQ_UA, NetworkType::Main).is_ok());
    assert!(pq_lookup::parse(R2_PQ_UA, NetworkType::Test).is_err());
    assert!(pq_lookup::parse(R2_PQ_UA, NetworkType::Regtest).is_err());

    // Truncated and garbage strings rejected.
    for bad in ["", "not-an-address", &R2_PQ_UA[..R2_PQ_UA.len() - 4]] {
        assert!(ZcashAddress::try_from_encoded(bad).is_err());
        assert!(unified::Address::decode(bad).is_err());
        assert!(unified::Ufvk::decode(bad).is_err());
        assert!(unified::Uivk::decode(bad).is_err());
    }

    // Verify `pq_lookup::encode` round-trips cleanly.
    let lookup_str = pq_lookup::encode(
        NetworkType::Main,
        PqReceiver::new(PqScheme::Bonsai, [9; 32]),
    );
    zakura_address_fuzz::check_decode_string(&lookup_str);
    assert!(pq_lookup::parse(&lookup_str, NetworkType::Main).is_ok());
}

#[test]
fn replay_checked_in_seeds() {
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));

    let decode_dir = manifest_dir.join("seeds/address_decode");
    let mut decode_count = 0usize;
    for entry in fs::read_dir(&decode_dir).expect("seeds/address_decode exists") {
        let path = entry.unwrap().path();
        if path.is_file() {
            let data = fs::read(&path).unwrap();
            zakura_address_fuzz::fuzz_address_decode(&data);
            decode_count += 1;
        }
    }
    assert!(
        decode_count >= 5,
        "expected checked-in address_decode seeds"
    );

    let container_dir = manifest_dir.join("seeds/unified_containers");
    let mut container_count = 0usize;
    for entry in fs::read_dir(&container_dir).expect("seeds/unified_containers exists") {
        let path = entry.unwrap().path();
        if path.is_file() {
            let data = fs::read(&path).unwrap();
            zakura_address_fuzz::fuzz_unified_containers(&data);
            container_count += 1;
        }
    }
    assert!(
        container_count >= 3,
        "expected checked-in unified_containers seeds"
    );
}
