//! Per-site results of attempting to replace assigned values.
use super::{CheckOutcome, ConstraintFailure};
use std::{collections::BTreeMap, string::String, vec::Vec};

/// Exact sets of sites with accepted mutations or no completed check.
#[derive(Default)]
pub(in super::super) struct Coverage<'a> {
    pub(in super::super) accepted_sites: &'a [&'a str],
    /// Sites where every sampled mutation prevented synthesis.
    pub(in super::super) untested_sites: &'a [&'a str],
}

#[derive(Debug, Default)]
struct MutationStats {
    attempted: usize,
    accepted: usize,
    hinoki_rejected: usize,
    halo2_rejected: usize,
    synthesis_failed: usize,
}

#[derive(Debug, Default)]
pub(in super::super) struct MutationReport(BTreeMap<String, MutationStats>);

impl MutationReport {
    pub(super) fn record(&mut self, site: &str, outcome: &CheckOutcome) {
        let stats = self.0.entry(site.into()).or_default();
        stats.attempted += 1;
        match outcome {
            CheckOutcome::Accepted(_) => stats.accepted += 1,
            CheckOutcome::Rejected(_, ConstraintFailure::Hinoki(_)) => stats.hinoki_rejected += 1,
            CheckOutcome::Rejected(_, ConstraintFailure::Halo2(_)) => stats.halo2_rejected += 1,
            CheckOutcome::SynthesisFailed(_) => stats.synthesis_failed += 1,
        }
    }

    fn sites(&self, matches: impl Fn(&MutationStats) -> bool) -> Vec<&str> {
        self.0
            .iter()
            .filter(|(_, stats)| matches(stats))
            .map(|(site, _)| site.as_str())
            .collect()
    }

    pub(in super::super) fn assert_coverage(&self, expected: Coverage<'_>) {
        assert!(!self.0.is_empty(), "no mutation results recorded");
        assert_eq!(
            self.sites(|s| s.accepted > 0),
            expected.accepted_sites,
            "unexpected accepted sites. Per-site counts: {:#?}",
            self.0
        );
        assert_eq!(
            self.sites(|s| s.attempted == s.synthesis_failed),
            expected.untested_sites,
            "unexpected untested sites. Per-site counts: {:#?}",
            self.0
        );
    }
}

#[test]
fn accepted_and_untested_sites_are_distinct() {
    let report = MutationReport(BTreeMap::from([
        (
            "accepted".into(),
            MutationStats {
                accepted: 1,
                attempted: 1,
                ..Default::default()
            },
        ),
        (
            "rejected".into(),
            MutationStats {
                hinoki_rejected: 1,
                synthesis_failed: 1,
                attempted: 2,
                ..Default::default()
            },
        ),
        (
            "unassigned".into(),
            MutationStats {
                synthesis_failed: 2,
                attempted: 2,
                ..Default::default()
            },
        ),
    ]));
    report.assert_coverage(Coverage {
        accepted_sites: &["accepted"],
        untested_sites: &["unassigned"],
    });
}

#[test]
#[should_panic(expected = "unexpected untested sites")]
fn a_site_without_a_completed_check_fails_coverage() {
    let mut report = MutationReport::default();
    report.record(
        "point",
        &CheckOutcome::SynthesisFailed(super::SynthesisFailure::Panicked),
    );
    report.assert_coverage(Coverage::default());
}
