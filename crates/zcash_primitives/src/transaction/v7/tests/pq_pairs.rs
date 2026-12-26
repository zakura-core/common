//! The consensus rule on the format and scheme pair of a PQ output.
//!
//! Decoding keeps every well-framed pair as its two bytes, so a transaction that names a
//! pair no rules define is well-formed and keeps its identifier. `pq_parameters_at`
//! decides at a block height whether a pair is defined, and
//! `TransactionData::check_pq_pairs` applies it to every PQ output a transaction creates
//! and every PQ coin it spends.

use alloc::vec::Vec;

use ::transparent::pq::ParameterSet;
use corez::io::ErrorKind;
use zcash_protocol::{
    consensus::{
        BlockHeight, BranchId, MAIN_NETWORK, NetworkType, NetworkUpgrade, Parameters, TEST_NETWORK,
    },
    value::MAX_MONEY,
};

use super::pq_vectors::{PQ_ONLY_TX, pq_parts, pq_spent, transaction, transaction_of, zat};
use crate::transaction::{
    Transaction,
    pq::PqPairError,
    v7::{Envelope, PqParts, PqTxOut, pq_parameters, pq_parameters_at},
};

/// A network of `network_type` that activates NU8 at `nu8`, and every earlier upgrade
/// at height 1. It does not schedule NU9.
#[derive(Clone)]
struct Nu8At {
    network_type: NetworkType,
    nu8: u32,
}

impl Parameters for Nu8At {
    fn network_type(&self) -> NetworkType {
        self.network_type
    }

    fn activation_height(&self, nu: NetworkUpgrade) -> Option<BlockHeight> {
        match nu {
            NetworkUpgrade::Nu9 => None,
            NetworkUpgrade::Nu8 => Some(BlockHeight::from_u32(self.nu8)),
            _ => Some(BlockHeight::from_u32(1)),
        }
    }
}

/// The networks the rule is checked on: one of each type, with NU8 at a different
/// height on each.
fn networks() -> [Nu8At; 3] {
    [
        Nu8At {
            network_type: NetworkType::Main,
            nu8: 3_500_000,
        },
        Nu8At {
            network_type: NetworkType::Test,
            nu8: 4_000_000,
        },
        Nu8At {
            network_type: NetworkType::Regtest,
            nu8: 12,
        },
    ]
}

/// The height at which `network` activates NU8.
fn nu8(network: &Nu8At) -> BlockHeight {
    BlockHeight::from_u32(network.nu8)
}

/// The encoding of a 400-zatoshi PQ output with the given pair.
fn wire(format: u8, scheme: u8) -> Vec<u8> {
    let mut bytes = 400u64.to_le_bytes().to_vec();
    bytes.extend_from_slice(&[format, scheme]);
    bytes.extend_from_slice(&[0x11; 32]);
    bytes
}

fn every_pair() -> impl Iterator<Item = (u8, u8)> {
    (0..=u8::MAX).flat_map(|format| (0..=u8::MAX).map(move |scheme| (format, scheme)))
}

/// The PQ-only vector with byte `offset` of its first PQ output set to `byte`, and that
/// output's position on the wire. Offset 8 is the format, and offset 9 the scheme.
fn pq_only_with(offset: usize, byte: u8) -> (Vec<u8>, usize) {
    let mut bytes = hex::decode(PQ_ONLY_TX).unwrap();
    let first_output = wire(0, 1);
    let at = bytes
        .windows(first_output.len())
        .position(|window| window == first_output)
        .expect("the PQ-only vector's first PQ output pays 400 zatoshis to 0x11..");
    bytes[at + offset] = byte;
    (bytes, at)
}

/// Every one of the 65,536 pairs decodes, keeps its two bytes and encodes to the bytes it
/// was read from. Only format 0 with scheme 1 selects a parameter set.
#[test]
fn every_well_framed_pair_decodes_and_keeps_its_bytes() {
    for (format, scheme) in every_pair() {
        let bytes = wire(format, scheme);
        let output = PqTxOut::read(&bytes[..]).unwrap();
        assert_eq!((output.format(), output.scheme()), (format, scheme));
        let mut rewritten = Vec::new();
        output.write(&mut rewritten).unwrap();
        assert_eq!(rewritten, bytes, "pair ({format}, {scheme})");
        let expected = ((format, scheme) == (0, 1)).then_some(ParameterSet::Bonsai);
        assert_eq!(output.parameters(), expected, "pair ({format}, {scheme})");
        assert_eq!(pq_parameters(format, scheme), expected);
        // `zcash_transparent` keeps the inverse of `ParameterSet::scheme` for format 0,
        // and it must agree with the table.
        if format == 0 {
            assert_eq!(ParameterSet::from_scheme(scheme), expected);
        }
        assert_eq!(
            output.pq_output().map(|output| output.parameters()),
            expected
        );
    }
}

/// The framing still fails to decode when it is short, and so does a value above
/// `MAX_MONEY`, whatever the pair.
#[test]
fn malformed_pq_outputs_still_fail_to_decode() {
    for (format, scheme) in [(0, 1), (0, 2), (1, 1), (0xff, 0xff)] {
        let bytes = wire(format, scheme);
        assert_eq!(bytes.len(), PqTxOut::SERIALIZED_SIZE);
        for length in 0..bytes.len() {
            assert_eq!(
                PqTxOut::read(&bytes[..length]).unwrap_err().kind(),
                ErrorKind::UnexpectedEof,
                "pair ({format}, {scheme}) cut to {length} bytes"
            );
        }
        for value in [MAX_MONEY + 1, u64::MAX] {
            let mut too_much = bytes.clone();
            too_much[..8].copy_from_slice(&value.to_le_bytes());
            assert_eq!(
                PqTxOut::read(&too_much[..]).unwrap_err().kind(),
                ErrorKind::InvalidData
            );
        }
    }
    // A transaction cut inside a PQ output with an undefined pair does not decode.
    let (bytes, at) = pq_only_with(9, 2);
    assert!(Transaction::read(&bytes[..at + 30], BranchId::Nu8).is_err());
}

/// A v7 transaction whose PQ output names an undefined pair decodes and writes the same
/// bytes, so its identifier and authorizing data commitment are those of its bytes. The
/// same transaction built from its parts has that identifier. The rule rejects it at
/// every height.
#[test]
fn a_transaction_with_an_undefined_pair_decodes_byte_exact_and_fails_the_rule() {
    let defined = Transaction::read(&hex::decode(PQ_ONLY_TX).unwrap()[..], BranchId::Nu8).unwrap();
    for (offset, byte) in [(9, 0), (9, 2), (9, 0xff), (8, 1), (8, 0xff)] {
        let (bytes, _) = pq_only_with(offset, byte);
        let tx = Transaction::read(&bytes[..], BranchId::Nu8).unwrap();
        let mut rewritten = Vec::new();
        tx.write(&mut rewritten).unwrap();
        assert_eq!(rewritten, bytes, "byte {offset} set to {byte}");
        let reread = Transaction::read(&rewritten[..], BranchId::Nu8).unwrap();
        assert_eq!(reread.txid(), tx.txid());
        assert_eq!(reread.auth_commitment(), tx.auth_commitment());
        let envelope = Envelope::read(&bytes[..]).unwrap();
        assert_eq!(envelope.txid(|_| None).unwrap(), tx.txid());
        assert_eq!(
            envelope.auth_digest(|_| None).unwrap(),
            tx.auth_commitment()
        );
        assert_ne!(tx.txid(), defined.txid());

        let output = tx.pq_parts().unwrap().outputs()[0];
        let pair = if offset == 8 { (byte, 1) } else { (0, byte) };
        assert_eq!((output.format(), output.scheme()), pair);
        assert_eq!(output.parameters(), None);
        for network in networks() {
            for height in [nu8(&network), nu8(&network) + 1_000_000] {
                assert_eq!(
                    tx.check_pq_pairs(&network, height, &pq_spent()),
                    Err(PqPairError::Output(0))
                );
            }
            assert_eq!(
                defined.check_pq_pairs(&network, nu8(&network), &pq_spent()),
                Ok(())
            );
        }
    }

    // The mixed vector with that output in place of its first, built from parts, has the
    // identifier of the decoded bytes.
    let (bytes, _) = pq_only_with(9, 2);
    let decoded = Transaction::read(&bytes[..], BranchId::Nu8).unwrap();
    let parts = pq_parts();
    let mut outputs = parts.outputs().to_vec();
    outputs[0] = PqTxOut::from_parts(zat(400), 0, 2, [0x11; 32]);
    let built = transaction_of(
        None,
        Some(PqParts::from_parts(parts.inputs().to_vec(), outputs)),
    );
    assert_eq!(built.txid(), decoded.txid());
    assert_eq!(built.auth_commitment(), decoded.auth_commitment());
}

/// Format 0 with scheme 1 (Bonsai) is defined from the NU8 activation height on each
/// network, and no other pair is defined at any height.
#[test]
fn only_bonsai_is_defined_and_only_from_nu8() {
    for network in networks() {
        let activation = nu8(&network);
        for (format, scheme) in every_pair() {
            let bonsai = (format, scheme) == (0, 1);
            assert_eq!(
                pq_parameters_at(&network, activation - 1, format, scheme),
                None,
                "{:?} pair ({format}, {scheme}) one block before NU8",
                network.network_type
            );
            for height in [activation, activation + 1, BlockHeight::from_u32(u32::MAX)] {
                assert_eq!(
                    pq_parameters_at(&network, height, format, scheme),
                    bonsai.then_some(ParameterSet::Bonsai),
                    "{:?} pair ({format}, {scheme}) at {height}",
                    network.network_type
                );
            }
        }
    }
    // Each public network defines Bonsai from its own NU8 activation height.
    bonsai_is_defined_from_nu8(&MAIN_NETWORK);
    bonsai_is_defined_from_nu8(&TEST_NETWORK);
}

/// A local network can schedule NU9 without NU8. The builder and the fee rules start
/// NU8's rules at NU9 there, and so does the pair rule.
#[test]
fn bonsai_is_defined_from_nu9_on_a_network_without_nu8() {
    use zcash_protocol::local_consensus::LocalNetwork;

    let at = |h: u32| Some(BlockHeight::from_u32(h));
    let network = LocalNetwork {
        overwinter: at(1),
        sapling: at(1),
        blossom: at(1),
        heartwood: at(1),
        canopy: at(1),
        nu5: at(1),
        nu6: at(1),
        nu6_1: at(1),
        nu6_2: at(1),
        nu6_3: at(1),
        nu7: at(1),
        nu8: None,
        nu9: at(20),
    };
    assert_eq!(pq_parameters_at(&network, 19.into(), 0, 1), None);
    for height in [20, 21, u32::MAX].map(BlockHeight::from_u32) {
        assert_eq!(
            pq_parameters_at(&network, height, 0, 1),
            Some(ParameterSet::Bonsai)
        );
        assert_eq!(pq_parameters_at(&network, height, 0, 2), None);
    }
}

/// Checks that `network` defines Bonsai from its NU8 activation height and not before.
fn bonsai_is_defined_from_nu8<P: Parameters>(network: &P) {
    let activation = network.activation_height(NetworkUpgrade::Nu8).unwrap();
    for height in [BlockHeight::from_u32(0), activation - 1] {
        assert_eq!(pq_parameters_at(network, height, 0, 1), None);
    }
    for height in [activation, BlockHeight::from_u32(u32::MAX)] {
        assert_eq!(
            pq_parameters_at(network, height, 0, 1),
            Some(ParameterSet::Bonsai)
        );
    }
}

/// The rule covers every PQ output a transaction creates and every PQ coin its PQ inputs
/// spend, and reports the first that fails. A transaction without PQ entries passes at
/// every height.
#[test]
fn the_rule_covers_every_pq_output_and_every_spent_pq_coin() {
    let undefined = |coin: PqTxOut, format, scheme| {
        PqTxOut::from_parts(coin.value(), format, scheme, *coin.commitment())
    };
    let mixed = transaction(Some(pq_parts()));
    let legacy_only = transaction(None);
    for network in networks() {
        let at = nu8(&network);
        assert_eq!(mixed.check_pq_pairs(&network, at, &pq_spent()), Ok(()));
        // Before NU8 no pair is defined, so the first output fails first.
        assert_eq!(
            mixed.check_pq_pairs(&network, at - 1, &pq_spent()),
            Err(PqPairError::Output(0))
        );
        for height in [0, 1, network.nu8 - 1, network.nu8].map(BlockHeight::from_u32) {
            assert_eq!(legacy_only.check_pq_pairs(&network, height, &[]), Ok(()));
        }

        for (format, scheme) in [(0, 0), (0, 2), (1, 1), (0xff, 0xff)] {
            let parts = pq_parts();
            let mut outputs = parts.outputs().to_vec();
            outputs[1] = undefined(outputs[1], format, scheme);
            let tx = transaction(Some(PqParts::from_parts(parts.inputs().to_vec(), outputs)));
            assert_eq!(
                tx.check_pq_pairs(&network, at, &pq_spent()),
                Err(PqPairError::Output(1))
            );

            // A spend of a coin with an undefined pair fails the rule, though the
            // transaction's own outputs pass it.
            let mut spent = pq_spent();
            spent[1] = undefined(spent[1], format, scheme);
            assert_eq!(
                mixed.check_pq_pairs(&network, at, &spent),
                Err(PqPairError::SpentCoin(1))
            );
        }
    }
}
