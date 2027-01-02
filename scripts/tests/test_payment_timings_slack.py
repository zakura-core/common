"""Check the Slack message about payment timings without posting it."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from payment_timings import OPERATIONS, ROUNDS, SIZES, THREADS
from payment_timings_slack import describe_trigger, message

URL = "https://github.com/zakura-core/common"


def report(**times):
    """The samples of one build type, where every sample of a revision takes the given time."""
    samples = [dict(build=build, notes=notes, operation=operation, threads=threads,
                    round=round_number, ms=ms, bytes=70000)
               for build, ms in times.items() for notes in SIZES for operation in OPERATIONS
               for threads in THREADS for round_number in range(ROUNDS)]
    return dict(title="Payments, shipped build", machine=dict(cpu="test CPU", cpus=4),
                samples=samples)


class PaymentTimingsSlackTest(unittest.TestCase):
    def test_names_what_was_timed(self):
        pull = dict(html_url=f"{URL}/pull/7", number=7, title="Fold <!channel> & bind")
        self.assertEqual(describe_trigger({"pull_request": pull}, URL),
                         f"<{URL}/pull/7|#7> Fold &lt;!channel&gt; &amp; bind")
        push = dict(head_commit=dict(id="a" * 40, message="Title\n\nBody"))
        self.assertEqual(describe_trigger(push, URL),
                         f"<{URL}/commit/{'a' * 40}|{'a' * 9}> on main: Title")
        self.assertEqual(describe_trigger(dict(ref="refs/heads/x"), URL),
                         "started by hand on refs/heads/x")

    def test_has_every_measurement_of_both_builds(self):
        text = message([report(before=100, after=80)] * 2, "PR", "run", failed=False)
        self.assertEqual(text.count("100.0 ms  80.0 ms  -20.0%"), 16)
        self.assertNotIn("builds were timed", text)

    def test_reports_a_revision_with_nothing_to_compare(self):
        text = message([report(after=80)] * 2, "PR", "run", failed=False)
        self.assertEqual(text.count("80.0 ms  -"), 16)

    def test_says_that_a_run_failed_or_left_out_a_build(self):
        text = message([report(before=1, after=1)], "PR", "run", failed=True)
        self.assertIn("timings failed", text)
        self.assertIn("1 of 2 builds were timed", text)


if __name__ == "__main__":
    unittest.main()
