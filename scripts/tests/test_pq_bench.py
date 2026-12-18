"""Exercise report completeness and variability without compiling the benchmarks."""
import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from pq_bench import load_rows, report


class Reports(unittest.TestCase):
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
            (folder / "heap.jsonl").write_text('{"case":"one"}\n{"id":"one"}\n')
            with self.assertRaisesRegex(ValueError, "incomplete workload"):
                report(folder)
