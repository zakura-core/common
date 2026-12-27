"""Cross-check the sampling arithmetic and Merkle size model."""
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import beep_query_budget as model


class QueryBudget(unittest.TestCase):
    def test_integer_rounding_is_conservative(self):
        for positions in (2, 4, 8, 16, 32):
            for agreement in range(1, positions):
                for queries in range(positions + 1):
                    self.assertGreaterEqual(
                        model.integer_upper_bound(positions, agreement, queries),
                        model.agreement_probability(positions, agreement, queries),
                    )
        self.assertEqual(model.integer_upper_bound(16, 8, 1), Fraction(1, 2))
        self.assertEqual(model.integer_upper_bound(16, 1, 2), 0)

    def test_payment_schedules_at_occupancy_boundaries(self):
        # The last words in a rounded block and first words in the next
        # straddle a sampling threshold or the packed-domain boundary.
        for words, minimum_log, expected in (
            (62_208, 16, (37, 28)),
            (62_209, 16, (38, 28)),
            (62_464, 16, (38, 28)),
            (62_465, 16, (32, 25)),
            (100_096, 17, (35, 27)),
            (100_097, 17, (36, 27)),
        ):
            with self.subTest(words=words):
                levels = self.levels(words, minimum_log)
                for level, queries in zip(levels, expected):
                    threshold = Fraction(1, 1 << (model.TARGET + 1 - model.QUERY_WORK))
                    self.assertEqual(model.current_queries(level), queries)
                    for probability in (
                        model.agreement_probability, model.integer_upper_bound,
                    ):
                        self.assertGreater(
                            probability(level.positions, level.agreement, queries - 1),
                            threshold,
                        )
                        self.assertLessEqual(
                            probability(level.positions, level.agreement, queries),
                            threshold,
                        )

    def test_payment_candidate_subtotals_and_half_budgets(self):
        for notes, (words, minimum_log) in model.PAYMENTS.items():
            first, second = self.levels(words, minimum_log)
            q1, q2 = map(model.current_queries, (first, second))
            expected_queries = (38, 28) if notes == 2 else (36, 27)
            self.assertEqual((q1, q2), expected_queries)

            for probability in (model.agreement_probability, model.integer_upper_bound):
                scale = 1 << (model.TARGET - model.QUERY_WORK)
                saved_query = scale * probability(first.positions, first.agreement, q1 - 1)
                less_work = (scale << 3) * probability(first.positions, first.agreement, q1)
                second_cost = scale * probability(second.positions, second.agreement, q2)
                self.assertGreater(saved_query, Fraction(1, 2))
                self.assertLess(less_work, Fraction(1, 2))
                self.assertLess(saved_query + second_cost, 1)
                self.assertLess(less_work + second_cost, 1)

    @staticmethod
    def levels(words, minimum_log):
        prefix = model.PAD_WORDS + model.ceil_div(words, model.BLOCK) * model.BLOCK
        return model.levels_for(max(minimum_log, model.ceil_log2(prefix)), prefix)

    def test_multiproof_size_against_all_subsets_of_a_small_tree(self):
        leaves = 8
        for queries in range(1, leaves + 1):
            counts = []
            for subset in combinations(range(leaves), queries):
                nodes = set(subset)
                siblings = 0
                for _ in range(leaves.bit_length() - 1):
                    siblings += sum((node ^ 1) not in nodes for node in nodes)
                    nodes = {node // 2 for node in nodes}
                counts.append(siblings)
            self.assertEqual(model.expected_siblings(leaves, queries),
                             Fraction(sum(counts), len(counts)))
            self.assertEqual(model.sibling_bounds(leaves, queries), (min(counts), max(counts)))


if __name__ == "__main__":
    unittest.main()
