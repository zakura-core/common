use super::*;

/// Mutates assigned values, and checks that whatever the constraints accept
/// still shows a spending key whose keys open the public commitment.
#[test]
fn accepts_only_mutations_that_leave_the_statement_true() {
    use crate::pq_shielded::{
        ironwood_joinsplit::tests::reference::prf_expand,
        testing::{Statement, coverage::Coverage, preimages as assigned_preimages},
    };

    let case = Case::vector(0);
    let (circuit, preimages) = case.witness();
    let hashes = captured_hashes().unwrap();
    let statement = Statement {
        key: &key().key,
        row_log: ROW_LOG,
        circuit: &circuit,
        instance: case.instance(),
        inputs: preimage_bits(&preimages),
        adapter: (),
    };
    let report = statement.check_mutations(48, |site, trace, instance| {
        let calls = assigned_preimages(trace, &hashes);
        let (sk, _) = calls[0].split_first_chunk::<KEY_BYTES>().unwrap();
        for call in &calls[..3] {
            assert_eq!(call[..KEY_BYTES], *sk, "{site}");
        }
        let fvk = FullViewingKey::from(&SpendingKey::from_bytes(*sk).unwrap());
        assert_eq!(
            calls[3][KEY_BYTES + 1..][..FVK_BYTES],
            fvk.to_bytes(),
            "{site}"
        );
        let commitment = KeyCommitment::from_bytes(prf_expand(&calls[3]));
        assert_eq!(
            instance[0],
            super::super::super::statement::commitment_words(&commitment),
            "{site}"
        );
    });
    report.assert_coverage(Coverage {
        rejected_sites: &[
            "binary BLAKE2b digest word",
            "canonical limb",
            "complement limb",
            "decomposition bit",
            "encoded nibble",
            "inverse",
            "limb carry",
            "packed word",
            "quotient limb",
            "remainder limb",
            "selected fixed point",
        ],
        partially_rejected_sites: &[],
        accepted_sites: &["preimage nibble"],
        untested_sites: &[],
    });
}
