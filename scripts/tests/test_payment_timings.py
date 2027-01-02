"""Check the comparison of payment timings without building or running a prover."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from payment_timings import (OPERATIONS, ROUNDS, SIZES, THREADS, collect, describe_change,
                             parse_samples, render, summarize)

MACHINE = dict(cpu="test CPU", cpus=4)


def printed(ms, *, sizes=SIZES):
    """What one run of the timing test prints when every sample takes `ms`."""
    lines = [f'payment-timing {{"notes":{notes},"operation":"{operation}","ms":{ms},"bytes":70000}}'
             for notes in sizes for operation in OPERATIONS]
    return "test ironwood_payment_timings ... " + "\n".join(lines) + "\nok\n"


def timed(before, after):
    """Samples of two builds, whose times are given for each round."""
    times = {"before": iter(before * len(THREADS)), "after": iter(after * len(THREADS))}
    return collect({"before": "before", "after": "after"},
                   lambda name, _threads: parse_samples(printed(next(times[name]))))


class PaymentTimingsTest(unittest.TestCase):
    def test_reads_a_sample_on_the_line_of_the_test_name(self):
        self.assertEqual(len(parse_samples(printed(1.5))), len(SIZES) * len(OPERATIONS))

    def test_refuses_a_run_that_measured_only_one_payment(self):
        with self.assertRaisesRegex(ValueError, "expected samples"):
            parse_samples(printed(1, sizes=(2,)))

    def test_builds_take_turns_to_go_first(self):
        order = []

        def run(name, _threads):
            order.append(name)
            return parse_samples(printed(1))

        collect({"before": "before", "after": "after"}, run)
        self.assertEqual(order[:6], ["before", "after", "after", "before", "before", "after"])

    def test_takes_the_median_and_the_spread_of_the_rounds(self):
        row = summarize(timed([100, 110, 104], [50, 50, 50]))[5, "verify", 4]
        self.assertEqual(row["before"]["ms"], 104)
        self.assertAlmostEqual(row["before"]["spread"], 10 / 104)
        self.assertEqual(row["after"], dict(ms=50, spread=0))

    def test_marks_only_a_change_within_the_spread_as_noise(self):
        before = dict(ms=100, spread=0.04)
        self.assertEqual(describe_change(before, dict(ms=103, spread=0.01)), "+3.0% (noise)")
        self.assertEqual(describe_change(before, dict(ms=90, spread=0.01)), "-10.0%")

    def test_refuses_uneven_rounds(self):
        samples = timed([1] * ROUNDS, [1] * ROUNDS)
        with self.assertRaisesRegex(ValueError, "uneven rounds"):
            summarize(samples[1:])

    def test_reports_every_measurement_of_one_or_two_builds(self):
        samples = timed([100] * ROUNDS, [80] * ROUNDS)
        both = render(samples, {"before": "", "after": ""}, "Title", MACHINE)
        self.assertEqual(both.count("| 100.00 ms | 80.00 ms | -20.0% | 0.0% |"), 8)
        alone = [sample for sample in samples if sample["build"] == "after"]
        report = render(alone, {"after": ""}, "Title", MACHINE)
        self.assertEqual(report.count("| 80.00 ms | 0.0% |"), 8)


if __name__ == "__main__":
    unittest.main()
