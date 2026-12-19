//! Stateless ZIP 316 public-key conversion. A computed receiver alone does
//! not authorize issuance. The wallet authenticates imports and records use.
use alloc::vec::Vec;
use transparent::pq::{ParameterSet, single_key, threshold::Threshold};
use zcash_address::unified::{ParseError, PqReceiver, PqScheme, pq_viewing::Full};

/// Return commitments in export order, retaining only complete threshold rows.
pub fn receivers(full: &Full<'_>) -> Result<Vec<[u8; 33]>, ParseError> {
    let invalid = || ParseError::InvalidEncoding("unsupported or invalid PQ viewing key".into());
    let parameters = ParameterSet::Bonsai;
    let receiver = |c| *PqReceiver::new(PqScheme::Bonsai, c).as_bytes();
    match full {
        Full::Single(keys) => keys
            .iter()
            .map(|k| {
                single_key::commitment(parameters, k)
                    .map(receiver)
                    .map_err(|_| invalid())
            })
            .collect(),
        Full::Threshold(policy) => {
            policy.validate().map_err(|_| invalid())?;
            (0..policy.complete_len())
                .map(|i| {
                    let script = Threshold::sorted(
                        parameters,
                        policy.threshold.into(),
                        policy.lists.iter().map(|l| l.keys[i].as_slice()),
                    )
                    .map_err(|_| invalid())?;
                    Ok(receiver(script.commitment()))
                })
                .collect()
        }
        Full::Unsupported { .. } => Err(invalid()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use zcash_protocol::{consensus::NetworkType, zip48::Policy};
    #[test]
    fn zip316_commitments() {
        for (bytes, expected) in [
            (
                "5a34385001000000010001010002010707070707070707070707070707070707070707070707070707070707070707300501039991080000010002030303030303030303030303030303030303030303030303030303030303030303030303030303030202020202020202020202020202020202020202020202020202020202020202020202020202020201060606060606060606060606060606060606060606060606060606060606060630050103999108000001010101010101010101010101010101010101010101010101010101010101010101010101010101010101",
                "01c28458ae25ccf2396aa9561e4c9d90a14944ada2d964ce761f5497c51c144a60",
            ),
            (
                "5a343850010000000100010100020107070707070707070707070707070707070707070707070707070707070707073005010399910800000100020303030303030303030303030303030303030303030303030303030303030303030303030303030302020202020202020202020202020202020202020202020202020202020202020202020202020202000101010101010101010101010101010101010101010101010101010101010101010101010101010101",
                "01c28458ae25ccf2396aa9561e4c9d90a14944ada2d964ce761f5497c51c144a60",
            ),
            (
                "5a3438500100000001000101090201080808080808080808080808080808080808080808080808080808080808080830050103999108000901000104040404040404040404040404040404040404040404040404040404040404040404040404040404000105050505050505050505050505050505050505050505050505050505050505050505050505050505",
                "0187a47f165b3028c1134f11ecf67c3746c32abfd2608f4e52f89f9ac7b164dd7a",
            ),
        ] {
            let raw = hex::decode(bytes).unwrap();
            let mut p = Policy::decode(NetworkType::Test, &raw).unwrap();
            for l in &mut p.lists {
                l.origin = None
            }
            let r = receivers(&Full::Threshold(p.clone())).unwrap();
            assert_eq!(r.len(), 1);
            assert_eq!(hex::encode(r[0]), expected);
            p.lists[0].keys = &[[23; 40]];
            assert_ne!(receivers(&Full::Threshold(p)).unwrap(), r);
        }
    }
}
