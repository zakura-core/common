//! Per-site results of attempting to replace assigned values.
use super::{CheckOutcome, ConstraintFailure, SynthesisFailure};
use std::{collections::BTreeMap, string::String, vec::Vec};

/// Exact, sorted site names. Every sample must complete unless explicitly listed below.
#[derive(Default)]
pub(in super::super) struct Coverage<'a> {
    /// Sites where every sampled mutation was rejected by a constraint.
    pub(in super::super) rejected_sites: &'a [&'a str],
    /// Subset of rejected_sites where every sample must fail the compiled check.
    pub(in super::super) required_hinoki_sites: &'a [&'a str],
    /// Sites with both synthesis failures and rejections, and the minimum number of rejections.
    pub(in super::super) partially_rejected_sites: &'a [(&'a str, usize)],
    /// Sites with at least one accepted mutation.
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
    failures: Vec<(usize, SynthesisFailure)>,
}

#[derive(Debug, Default)]
pub(in super::super) struct MutationReport(BTreeMap<String, MutationStats>);

impl MutationReport {
    pub(super) fn record(&mut self, site: &str, index: usize, outcome: CheckOutcome) {
        let stats = self.0.entry(site.into()).or_default();
        stats.attempted += 1;
        match outcome {
            CheckOutcome::Accepted(_) => stats.accepted += 1,
            CheckOutcome::Rejected(_, ConstraintFailure::Hinoki(_)) => stats.hinoki_rejected += 1,
            CheckOutcome::Rejected(_, ConstraintFailure::Halo2(_)) => stats.halo2_rejected += 1,
            CheckOutcome::SynthesisFailed(reason) => stats.failures.push((index, reason)),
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
            self.sites(|s| !s.failures.is_empty() && s.failures.len() < s.attempted),
            expected
                .partially_rejected_sites
                .iter()
                .map(|&(site, _)| site)
                .collect::<Vec<_>>(),
            "unexpected partial synthesis failures. Results by site: {:#?}",
            self.0
        );
        for &(site, minimum) in expected.partially_rejected_sites {
            let stats = &self.0[site];
            assert!(
                stats.accepted == 0 && stats.hinoki_rejected + stats.halo2_rejected >= minimum,
                "expected at least {minimum} rejections and no acceptances at {site}, got {stats:?}"
            );
        }
        assert_eq!(
            self.sites(|s| s.hinoki_rejected + s.halo2_rejected == s.attempted),
            expected.rejected_sites,
            "unexpected rejected sites. Per-site counts: {:#?}",
            self.0
        );
        // Halo2 can catch assignments eliminated during compilation. For these
        // sites it must never be the only checker that catches a mutation.
        for &site in expected.required_hinoki_sites {
            let stats = &self.0[site];
            assert_eq!(
                stats.hinoki_rejected, stats.attempted,
                "Hinoki must reject every mutation at {site}, got {stats:?}"
            );
        }
        assert_eq!(
            self.sites(|s| s.accepted > 0),
            expected.accepted_sites,
            "unexpected accepted sites. Per-site counts: {:#?}",
            self.0
        );
        assert_eq!(
            self.sites(|s| s.attempted == s.failures.len()),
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
                attempted: 1,
                ..Default::default()
            },
        ),
        (
            "unassigned".into(),
            MutationStats {
                failures: std::vec![
                    (0, SynthesisFailure::Unassigned),
                    (1, SynthesisFailure::Unassigned)
                ],
                attempted: 2,
                ..Default::default()
            },
        ),
    ]));
    report.assert_coverage(Coverage {
        rejected_sites: &["rejected"],
        required_hinoki_sites: &["rejected"],
        partially_rejected_sites: &[],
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
        7,
        CheckOutcome::SynthesisFailed(SynthesisFailure::Panicked),
    );
    report.assert_coverage(Coverage::default());
}

#[test]
#[should_panic(expected = "unexpected partial synthesis failures")]
fn one_rejection_cannot_hide_failed_assignments() {
    let mut report = MutationReport::default();
    for index in 0..15 {
        report.record(
            "point",
            index,
            CheckOutcome::SynthesisFailed(SynthesisFailure::Unassigned),
        );
    }
    let stats = report.0.get_mut("point").unwrap();
    stats.attempted += 1;
    stats.hinoki_rejected += 1;
    report.assert_coverage(Coverage {
        rejected_sites: &["point"],
        ..Default::default()
    });
}

#[test]
#[should_panic(expected = "unexpected rejected sites")]
fn a_missing_rejected_site_fails_even_when_another_site_is_checked() {
    let report = MutationReport(BTreeMap::from([(
        "point".into(),
        MutationStats {
            attempted: 1,
            halo2_rejected: 1,
            ..Default::default()
        },
    )]));
    report.assert_coverage(Coverage {
        rejected_sites: &["point", "scalar"],
        ..Default::default()
    });
}

#[test]
#[should_panic(expected = "expected at least 2 rejections")]
fn a_known_partial_site_must_keep_its_minimum_number_of_checks() {
    let report = MutationReport(BTreeMap::from([(
        "point".into(),
        MutationStats {
            attempted: 3,
            halo2_rejected: 1,
            failures: std::vec![
                (1, SynthesisFailure::Panicked),
                (2, SynthesisFailure::Unassigned)
            ],
            ..Default::default()
        },
    )]));
    report.assert_coverage(Coverage {
        partially_rejected_sites: &[("point", 2)],
        ..Default::default()
    });
}

#[test]
#[should_panic(expected = "Hinoki must reject every mutation at digest")]
fn a_halo2_rejection_cannot_replace_a_required_hinoki_rejection() {
    let report = MutationReport(BTreeMap::from([(
        "digest".into(),
        MutationStats {
            attempted: 2,
            hinoki_rejected: 1,
            halo2_rejected: 1,
            ..Default::default()
        },
    )]));
    report.assert_coverage(Coverage {
        rejected_sites: &["digest"],
        required_hinoki_sites: &["digest"],
        ..Default::default()
    });
}
