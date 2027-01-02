"""Check the Slack message about payment timings without posting it."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from payment_timings import OPERATIONS, ROUNDS, SIZES, THREADS
from payment_timings_slack import describe_trigger, message

URL = "https://github.com/zakura-core/common"
SETUPS = [(machine, build) for machine in ("ice-lake", "skylake", "zen5")
          for build in ("shipped", "tuned")]


def report(machine="skylake", build="shipped", change=0, changes=None, compared=True):
    """The samples of one setup. Every sample took 1000 ms before, and `change` more after.
    `changes` has other changes for some measurements."""
    samples = []
    for notes in SIZES:
        for operation in OPERATIONS:
            for threads in THREADS:
                own = (changes or {}).get((notes, operation, threads), change)
                times = dict(before=1000) if compared else {}
                times["after"] = 1000 * (1 + own)
                samples += [dict(build=revision, notes=notes, operation=operation,
                                 threads=threads, round=number, ms=ms, bytes=70000)
                            for revision, ms in times.items() for number in range(ROUNDS)]
    setup = dict(machine=machine, build=build, before="aaa" if compared else None, after="bbb")
    return dict(setup=setup, machine=dict(cpu="Test <CPU>", cpus=4), samples=samples)


def all_setups(**last):
    """Reports of all setups, where only the last one differs."""
    return [report(*setup) for setup in SETUPS[:-1]] + [report(*SETUPS[-1], **last)]


def send(reports, failed=False):
    return message(reports, "PR", "https://run", failed)["blocks"]


def headline(blocks):
    return blocks[0]["text"]["text"]


def boxes(blocks):
    return [block for block in blocks if block["type"] == "container"]


def titles(blocks):
    return [box["title"]["text"] for box in boxes(blocks)]


def cells(table):
    return [[cell["text"] for cell in row] for row in table["rows"]]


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

    def test_shows_the_result_and_the_times_on_4_threads_of_every_setup(self):
        blocks = send(all_setups(change=-0.2, changes={(2, "verify", 4): -0.3, (5, "prove", 4): 0}))
        self.assertEqual(headline(blocks), ":stopwatch: Payment timings: faster on 1 of 6 setups")
        self.assertEqual(blocks[1]["text"]["text"],
                         "PR\n`bbb` compared with `aaa` · <https://run|Open run>")
        self.assertEqual(blocks[2]["text"]["text"], "*Payments on 4 threads*")
        self.assertEqual(cells(blocks[3]), [
            ["Setup", "2x2 prove", "2x2 verify", "5x5 prove", "5x5 verify"],
            ["Ice Lake · default build"] + ["1,000 ms, same"] * 4,
            ["Ice Lake · all speedups"] + ["1,000 ms, same"] * 4,
            ["Skylake · default build"] + ["1,000 ms, same"] * 4,
            ["Skylake · all speedups"] + ["1,000 ms, same"] * 4,
            ["Zen 5 · default build"] + ["1,000 ms, same"] * 4,
            ["Zen 5 · all speedups", "800 ms, -20.0%", "700 ms, -30.0%", "1,000 ms, same",
             "800 ms, -20.0%"]])

    def test_every_table_is_in_a_closed_box_with_its_result(self):
        blocks = send(all_setups(change=-0.2))
        self.assertEqual(titles(blocks), [
            "Ice Lake · default build: no change", "Ice Lake · all speedups: no change",
            "Skylake · default build: no change", "Skylake · all speedups: no change",
            "Zen 5 · default build: no change", "Zen 5 · all speedups: 20.0% faster",
            "What do these mean?"])
        for box in boxes(blocks):
            self.assertTrue(box["is_collapsible"] and box["default_collapsed"])
        cpu, table = boxes(blocks)[5]["child_blocks"]
        self.assertEqual(cpu["elements"][0]["text"], "Test &lt;CPU&gt;, 4 vCPUs")
        rows = cells(table)
        self.assertEqual([row[:2] for row in rows[1:]],
                         [[f"{notes}x{notes} {operation}", str(threads)] for notes in SIZES
                          for operation in OPERATIONS for threads in THREADS])
        self.assertEqual({tuple(row[2:]) for row in rows[1:]},
                         {("1,000 ms", "800 ms", "-20.0% ± 0.0%")})

    def test_marks_noise_as_the_same_but_shows_its_size(self):
        table = boxes(send(all_setups(change=0.009)))[5]["child_blocks"][1]
        self.assertEqual({row[4] for row in cells(table)[1:]}, {"same (+0.9% ± 0.0%)"})

    def test_says_how_many_measurements_changed_and_in_which_direction(self):
        some = {(2, "prove", 1): 0.02, (5, "prove", 4): 0.04}
        blocks = send(all_setups(changes=some))
        self.assertIn("slower on 1 of 6 setups", headline(blocks))
        self.assertEqual(titles(blocks)[5], "Zen 5 · all speedups: 2 of 8 measurements 2.0–4.0% slower")
        blocks = send(all_setups(changes={**some, (2, "verify", 1): -0.03}))
        self.assertIn("slower on 1, faster on 1 of 6 setups", headline(blocks))
        self.assertEqual(titles(blocks)[5], "Zen 5 · all speedups: 1 of 8 faster, 2 slower")

    def test_reports_a_revision_with_nothing_to_compare(self):
        blocks = send([report(*setup, compared=False) for setup in SETUPS])
        self.assertIn("nothing to compare with", headline(blocks))
        self.assertEqual(blocks[1]["text"]["text"], "PR\n<https://run|Open run>")
        self.assertEqual(cells(blocks[3])[1][1:], ["1,000 ms"] * 4)
        self.assertEqual(cells(boxes(blocks)[0]["child_blocks"][1])[1][2:], ["-", "1,000 ms", "-"])

    def test_says_that_a_run_failed_or_left_out_a_setup(self):
        blocks = send([report()], failed=True)
        self.assertEqual(headline(blocks), ":red_circle: Payment timings failed")
        self.assertIn("1 of 6 setups finished", blocks[1]["text"]["text"])
        self.assertEqual(len(send([], failed=True)), 2)

    def test_stays_within_the_limits_of_slack(self):
        several = {(2, "prove", 1): -0.021, (5, "prove", 4): -0.123}
        blocks = send([report(*setup, changes=several) for setup in SETUPS])
        self.assertLessEqual(len(blocks), 50)
        self.assertLessEqual(max(map(len, [headline(blocks), *titles(blocks)])), 150)
        children = [child for box in boxes(blocks) for child in box["child_blocks"]]
        tables = [block for block in blocks + children if block["type"] == "table"]
        self.assertLess(sum(len(cell) for table in tables for row in cells(table) for cell in row),
                        10_000)
        sections = [block for block in blocks + children if block["type"] == "section"]
        self.assertLess(max(len(block["text"]["text"]) for block in sections), 3000)


if __name__ == "__main__":
    unittest.main()
