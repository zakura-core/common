use super::*;

/// Mutates assigned values, and checks that whatever the constraints accept
/// still shows a spending key whose keys open the public commitment.
#[test]
fn accepts_only_mutations_that_leave_the_statement_true() {
    use crate::pq_shielded::{
        testing::reference,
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
        if let Err(error) = reference::authorization(&calls, instance) {
            panic!("{site}: {error}");
        }
    });
    report.assert_coverage(Coverage {
        required_hinoki_sites: &[
            "binary BLAKE2b digest word",
            "canonical limb",
            "encoded nibble",
        ],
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
