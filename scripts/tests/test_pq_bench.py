"""Exercise report completeness and variability without compiling the benchmarks."""
import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from pq_bench import expected_cases, expected_measurements, load_rows, report


def verification_run(folder, *, omit=None):
    metadata = dict(profile="smoke", component="verification", trials=1,
                    revision="test", cpu="test", os="test")
    (folder / "metadata.json").write_text(json.dumps(metadata))
    (folder / "0").mkdir()
    rows = []
    for case in sorted(expected_cases("smoke")):
        rows.append(dict(case=case, oversized=False, bytes=8000, signatures=1,
                         actions=10, fee=50000, output=950000))
        for operation in ("verification_prepare", "verification_input",
                          "verification_all", "verification_total"):
            if operation != omit:
                rows.append(dict(case=case, operation=operation, id=f"{case}-{operation}"))
    (folder / "0/timing.jsonl").write_text("\n".join(map(json.dumps, rows)))
    for row in rows:
        if "id" in row:
            row["memory"] = dict(allocations=1, allocated_bytes=8, peak_extra_bytes=8)
    (folder / "heap.jsonl").write_text("\n".join(map(json.dumps, rows)))


class Reports(unittest.TestCase):
    def test_shared_payments_keep_their_individual_comparisons(self):
        for profile in ("smoke", "full"):
            cases = expected_cases(profile)
            for label in ("same", "two-of-three", "three-of-five"):
                self.assertIn(f"{label}-2-individual", cases)
                self.assertIn(f"{label}-2-shared", cases)
            self.assertIn("sweep-50-shared", cases)
            self.assertNotIn("sweep-50-individual", cases)
        self.assertIn("sweep-7250-shared", expected_cases("full"))

    def test_repeated_key_payments_appear_once(self):
        cases = expected_cases("full")
        self.assertIn("payment-1-individual", cases)
        for count in (2, 5):
            self.assertIn(f"same-{count}-individual", cases)
            self.assertNotIn(f"payment-{count}-individual", cases)

    def test_operations_depend_on_signing_policy_and_relay_size(self):
        cases = {"payment-1-individual": {"oversized": False},
                 "two-of-three-1-individual": {"oversized": False},
                 "same-40-individual": {"oversized": True}}
        operations = expected_measurements(cases, "all")
        self.assertIn("regular-signing_setup", operations)
        self.assertIn("custody-signing_verify", operations)
        self.assertIn("payment-1-individual-signing_batch", operations)
        self.assertNotIn("two-of-three-1-individual-signing_batch", operations)
        self.assertIn("two-of-three-1-individual-pczt_combine", operations)
        self.assertNotIn("payment-1-individual-pczt_combine", operations)
        self.assertNotIn("same-40-individual-payment_complete", operations)
        self.assertEqual(expected_measurements(cases, "payment"),
                         {"payment-1-individual-payment_complete",
                          "two-of-three-1-individual-payment_complete"})

    def test_both_runs_missing_all_input_checks(self):
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            verification_run(folder, omit="verification_all")
            with self.assertRaisesRegex(ValueError, "verification_all"):
                report(folder)

    def test_verification_scope_and_fee_assumptions_in_report(self):
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            verification_run(folder)
            report(folder)
            text = (folder / "report.md").read_text()
            self.assertIn("only verify PQ inputs", text)
            self.assertIn("local rate of 5,000 zatoshis per action", text)
            self.assertIn("ZIP 2009", text)
            self.assertIn("1,000 zatoshis per action", text)

    def test_reject_empty_and_duplicate_samples(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "data.jsonl"
            for rows in ("", '{"case":"a"}\n{"id":"a"}\n{"id":"a"}\n'):
                path.write_text(rows)
                with self.assertRaises(ValueError):
                    load_rows(path)

    def test_missing_cases_fail_before_reporting(self):
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            (folder / "metadata.json").write_text(json.dumps({"profile": "full", "trials": 3}))
            (folder / "heap.jsonl").write_text(
                '{"case":"one"}\n{"id":"one-check","case":"one","operation":"check"}\n')
            with self.assertRaisesRegex(ValueError, "incomplete workload"):
                report(folder)

    def test_mislabeled_operation_cannot_replace_a_missing_check(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "data.jsonl"
            path.write_text('{"case":"one"}\n{"id":"one-check","case":"one","operation":"other"}\n')
            with self.assertRaisesRegex(ValueError, "inconsistent measurement"):
                load_rows(path)
