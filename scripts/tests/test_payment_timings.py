"""Check the comparison of payment timings without building or running a prover."""
import contextlib
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from payment_timings import (OPERATIONS, ROUNDS, SIZES, THREADS, collect, describe_change,
                             main, parse_samples, render, run_build, summarize)

MACHINE = dict(cpu="test CPU", cpus=4)


def printed(ms, *, sizes=SIZES):
    """What one run of the timing test prints when every sample takes `ms`."""
    lines = [f'payment-timing {{"notes":{notes},"operation":"{operation}","ms":{ms},"bytes":70000}}'
             for notes in sizes for operation in OPERATIONS]
    return "test ironwood_payment_timings ... " + "\n".join(lines) + "\nok\n"


def contents(slot):
    return slot.read_bytes().rstrip(b"\0").decode()


def collect_with(run):
    """Collect samples of two programs that contain only their name."""
    with tempfile.TemporaryDirectory() as directory:
        builds = {name: Path(directory) / name for name in ("before", "after")}
        for name, program in builds.items():
            program.write_text(name)
        return collect(builds, run, directory)


def timed(before, after):
    """Samples of two builds, whose times are given for each round."""
    times = {"before": iter(before * len(THREADS)), "after": iter(after * len(THREADS))}
    return collect_with(lambda slot, _threads: parse_samples(printed(next(times[contents(slot)]))))


def fake_program(directory, name, ms):
    """A program that prints the samples of a timing run at once."""
    program = Path(directory) / name
    program.write_text(f"#!/bin/sh\necho '{printed(ms)}'\n")
    program.chmod(0o755)
    return str(program)


class PaymentTimingsTest(unittest.TestCase):
    def test_reads_a_sample_on_the_line_of_the_test_name(self):
        self.assertEqual(len(parse_samples(printed(1.5))), len(SIZES) * len(OPERATIONS))

    def test_refuses_a_run_that_measured_only_one_payment(self):
        with self.assertRaisesRegex(ValueError, "expected samples"):
            parse_samples(printed(1, sizes=(2,)))

    def test_tells_the_program_how_many_threads_and_proofs_to_use(self):
        with tempfile.TemporaryDirectory() as directory:
            program = Path(directory) / "program"
            # It reports its thread count as the time and its proof count as the proof size.
            sample = printed("'$RAYON_NUM_THREADS'").replace("70000", "'$PAYMENT_TIMING_PROOFS'")
            program.write_text(f"#!/bin/sh\necho '{sample}'\n")
            program.chmod(0o755)
            samples = run_build(str(program), threads=4, proofs=1)
        self.assertEqual({(sample["ms"], sample["bytes"]) for sample in samples}, {(4, 1)})

    def test_names_the_setup_in_the_report_and_keeps_it_with_the_samples(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "timings"
            with contextlib.redirect_stdout(io.StringIO()):
                main(["--before", fake_program(directory, "before", 100), "--before-commit", "aaa",
                      "--after", fake_program(directory, "after", 80), "--after-commit", "bbb",
                      "--machine", "zen5", "--build", "tuned", "--output", str(output)])
            saved = json.loads((output / "samples.json").read_text())
            report = (output / "report.md").read_text()
        self.assertEqual(saved["setup"],
                         dict(machine="zen5", build="tuned", before="aaa", after="bbb"))
        self.assertTrue(report.startswith("## Payments, tuned build on zen5, bbb against aaa\n"))

    def test_builds_take_turns_to_go_first(self):
        order = []

        def run(slot, _threads):
            order.append(contents(slot))
            return parse_samples(printed(1))

        collect_with(run)
        self.assertEqual(order[:6], ["before", "after", "after", "before", "before", "after"])

    def test_builds_of_a_round_run_from_the_same_file(self):
        files = []

        def run(slot, _threads):
            files.append((slot, slot.stat().st_ino))
            return parse_samples(printed(1))

        collect_with(run)
        self.assertEqual(files[::2], files[1::2])
        self.assertEqual(len(set(files)), ROUNDS * len(THREADS))

    def test_takes_the_median_of_all_samples_and_of_each_round(self):
        before = [100, 110, 104, 104, 104, 104, 104, 104, 104, 90]
        row = summarize(timed(before, [50] * ROUNDS))[5, "verify", 4]
        self.assertEqual(row["before"], dict(ms=104, rounds=before))
        self.assertEqual(row["after"], dict(ms=50, rounds=[50] * ROUNDS))

    def test_marks_only_a_change_within_the_margin_as_noise(self):
        before = dict(rounds=[100] * ROUNDS)
        # The changes of the rounds have a standard deviation of 2.108 points.
        unsure = dict(rounds=[99, 103] * (ROUNDS // 2))
        self.assertEqual(describe_change(before, unsure), "+1.0% ± 2.2% (noise)")
        faster = dict(rounds=[88, 92] * (ROUNDS // 2))
        self.assertEqual(describe_change(before, faster), "-10.0% ± 2.2%")

    def test_a_steady_change_of_under_1_percent_is_noise(self):
        before = dict(rounds=[1000] * ROUNDS)
        self.assertEqual(describe_change(before, dict(rounds=[1009] * ROUNDS)),
                         "+0.9% ± 0.0% (noise)")
        self.assertEqual(describe_change(before, dict(rounds=[1012] * ROUNDS)), "+1.2% ± 0.0%")

    def test_a_slow_spell_that_affects_both_builds_is_not_a_change(self):
        spell = [100] * 5 + [150] * 5
        self.assertEqual(describe_change(dict(rounds=spell), dict(rounds=[ms * 0.9 for ms in spell])),
                         "-10.0% ± 0.0%")

    def test_refuses_uneven_rounds(self):
        samples = timed([1] * ROUNDS, [1] * ROUNDS)
        with self.assertRaisesRegex(ValueError, "uneven rounds"):
            summarize(samples[1:])

    def test_reports_every_measurement_of_one_or_two_builds(self):
        samples = timed([100] * ROUNDS, [80] * ROUNDS)
        both = render(samples, {"before": "", "after": ""}, "Title", MACHINE)
        self.assertEqual(both.count("| 100.00 ms | 80.00 ms | -20.0% ± 0.0% |"), 8)
        alone = [sample for sample in samples if sample["build"] == "after"]
        report = render(alone, {"after": ""}, "Title", MACHINE)
        self.assertEqual(report.count("| 80.00 ms |"), 8)


if __name__ == "__main__":
    unittest.main()
