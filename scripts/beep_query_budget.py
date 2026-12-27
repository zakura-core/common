#!/usr/bin/env python3
"""Model the query subtotal and BEEP opening size for Bonsai payments."""

import argparse
from dataclasses import dataclass
from fractions import Fraction
from math import comb, isqrt

# Mirror the wide-fold payment profile and its BEEP wire format. See
# crates/hinoki/docs/beep-query-budget.md for the model's scope.
PAYMENTS = {2: (62_280, 16), 5: (100_656, 17)}  # Occupied words, minimum packed log.
PAD_WORDS = 3_072
FOLD_LOGS = (4, 4)
RATE_LOGS = (6, 8)
SLACK_LOGS = (14, 10)
DEFAULT_SLACK_LOG = 8
QUERY_WORK = 18
TARGET = 128
FIELD_BITS = 128
BINDING_SAMPLES = 2
FIELD_BYTES = FIELD_BITS // 8
HASH_BYTES = SALT_BYTES = 32
NONCE_BYTES = 8
PRECISION = 64  # Mantissa precision in Hinoki's distinct_queries.
BLOCK = 1 << sum(FOLD_LOGS)
ROW_WIDTHS = (1 << FOLD_LOGS[0], (1 << FOLD_LOGS[1]) - 1)


def ceil_div(n, d):
    return -(-n // d)


def ceil_log2(n):
    return (n - 1).bit_length()


def ceil_sqrt(n):
    return 1 + isqrt(n - 1)


@dataclass(frozen=True)
class Level:
    positions: int
    agreement: int
    fold_sample_bits: int
    list_size: int

    def fold_samples(self, log):
        return ceil_div(self.fold_sample_bits, FIELD_BITS - log)

    def binding_samples(self, log):
        return ceil_div(TARGET + 2 * ceil_log2(self.list_size), FIELD_BITS - log)


def levels_for(packed_log, prefix):
    levels = []
    log = packed_log
    for fold_log, rate_log, slack_log in zip(FOLD_LOGS, RATE_LOGS, SLACK_LOGS):
        log -= fold_log
        positions = 1 << (log + rate_log)
        dimension = prefix >> (packed_log - log)
        agreement = ceil_sqrt(positions * dimension) + ceil_div(positions, 1 << slack_log)
        overlap = dimension - 1
        list_size = positions * (agreement - overlap) // (
            agreement**2 - positions * overlap
        )

        # The default calculation uses the full domain. Both payment rates
        # are even powers of two, so their square roots are exact.
        rate_root = Fraction(1, 1 << (rate_log // 2))
        default_threshold = rate_root + Fraction(1, 1 << DEFAULT_SLACK_LOG)
        default_agreement = int(positions * default_threshold)
        inverse = 1 / (default_threshold**2 - rate_root**2)
        default_list = ceil_div(inverse.numerator, inverse.denominator)
        default_bits = (
            TARGET + 3 * (FIELD_BITS + ceil_log2(default_list))
            + 2 * ceil_log2(positions - default_agreement + 1)
        )
        minimum_bits = (
            TARGET + 3 * (FIELD_BITS + ceil_log2(list_size))
            - 2 * ((positions - agreement + 1).bit_length() - 1)
        )
        levels.append(Level(positions, agreement, max(default_bits, minimum_bits), list_size))
    return levels


def agreement_probability(positions, agreement, queries):
    return Fraction(comb(agreement, queries), comb(positions, queries))


def integer_upper_bound(positions, agreement, queries):
    """Return Hinoki's normalized integer bound as an exact fraction."""
    if queries > agreement:
        return Fraction(0)
    mantissa = 1 << PRECISION
    exponent = PRECISION
    for i in range(queries):
        mantissa = ceil_div(mantissa * (agreement - i), positions - i)
        shift = PRECISION + 1 - mantissa.bit_length()
        mantissa <<= shift
        exponent += shift
    return Fraction(mantissa, 1 << exponent)


def current_queries(level):
    positions, agreement = level.positions, level.agreement
    threshold = Fraction(1, 1 << (TARGET + 1 - QUERY_WORK))
    for queries in range(1, agreement + 2):
        upper = integer_upper_bound(positions, agreement, queries)
        if upper <= threshold:
            return queries
    raise AssertionError("query bound must reach zero when agreement is exhausted")


def expected_siblings(positions, queries):
    """Expected Merkle multiproof siblings for a uniform distinct subset."""
    total = comb(positions, queries)
    siblings = 0
    for log in range(positions.bit_length() - 1):
        block = 1 << log
        # Supply this child when it is empty and its parent is occupied.
        siblings += (positions // block) * (
            comb(positions - block, queries) - comb(positions - 2 * block, queries)
        )
    return Fraction(siblings, total)


def sibling_bounds(positions, queries):
    widths = range(1, positions.bit_length() - 1)
    smallest = sum(ceil_div(queries, 1 << i) for i in widths)
    largest = sum(min(queries, positions >> i) for i in widths)
    return 2 + smallest - queries, 2 + largest - queries


def mask_views(packed_log, prefix, levels, queries):
    views = BINDING_SAMPLES
    log = packed_log
    for level, fold_log in zip(levels, FOLD_LOGS):
        for _ in range(fold_log):
            log -= 1
            views += 2 * level.fold_samples(log) + 2
    views += levels[1].binding_samples(packed_log - FOLD_LOGS[0])
    views += prefix // BLOCK
    views += sum(count * lanes for count, lanes in zip(queries, ROW_WIDTHS))
    return views


def report(words, minimum_log):
    prefix = PAD_WORDS + ceil_div(words, BLOCK) * BLOCK
    packed_log = max(minimum_log, ceil_log2(prefix))
    levels = levels_for(packed_log, prefix)
    current = tuple(current_queries(level) for level in levels)
    q1, q2 = current
    print(f"occupied={words} prefix={prefix} packed={1 << packed_log}")
    site_counts = ", ".join(f"{level.positions}/{level.agreement}" for level in levels)
    print(f"sites/agreement: {site_counts}")
    print("option              q1+q2   g1+g2       exact       upper   model"
          "     rows+salts    siblings    mean bytes     bytes range    views  query trials")
    for name, queries, work in (
        ("current", current, (QUERY_WORK, QUERY_WORK)),
        ("one fewer query", (q1 - 1, q2), (QUERY_WORK, QUERY_WORK)),
        ("less grinding", current, (QUERY_WORK - 3, QUERY_WORK)),
    ):
        exact = upper = siblings = Fraction(0)
        low = high = 0
        for level, q, g in zip(levels, queries, work):
            positions, agreement = level.positions, level.agreement
            scale = 1 << (TARGET - g)
            exact += scale * agreement_probability(positions, agreement, q)
            upper += scale * integer_upper_bound(positions, agreement, q)
            siblings += expected_siblings(positions, q)
            lo, hi = sibling_bounds(positions, q)
            low += lo
            high += hi

        views = mask_views(packed_log, prefix, levels, queries)
        row_bytes = sum(count * lanes for count, lanes in zip(queries, ROW_WIDTHS))
        row_bytes *= FIELD_BYTES
        salt_bytes = sum(queries) * SALT_BYTES
        nonce_count = 2 * (sum(FOLD_LOGS) + len(FOLD_LOGS))
        fixed = (views - BINDING_SAMPLES) * FIELD_BYTES + salt_bytes
        fixed += nonce_count * NONCE_BYTES + HASH_BYTES  # Intermediate root.
        expected = fixed + HASH_BYTES * siblings
        length_range = f"{fixed + HASH_BYTES * low}..{fixed + HASH_BYTES * high}"
        trials = sum(1 << g for g in work)
        budget = "within" if upper <= 1 else "over"
        print(f"{name:<19} {queries[0]}+{queries[1]}   {work[0]}+{work[1]}   "
              f"{float(exact):10.6f}  {float(upper):10.6f}  {budget:>6}     "
              f"{row_bytes:5}+{salt_bytes:<5} "
              f"{float(siblings):9.2f} {float(expected):12.1f} {length_range:>16} "
              f"{views:8} {trials:13}")
        if exact <= 1 < upper:
            print("  The exact subtotal meets the model budget, but the integer upper bound does not.")
        data_per_lane = ceil_div(words, BLOCK)
        hidden_pads = PAD_WORDS - ceil_div(PAD_WORDS, BLOCK)
        if views > PAD_WORDS or data_per_lane > hidden_pads:
            print("  Exceeds the compact mask limits.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--notes", type=int, choices=PAYMENTS, help="select one payment size")
    parser.add_argument("--occupied-words", type=int, help="override occupancy for --notes")
    parser.add_argument("--neighbor-blocks", type=int, default=0,
                        help="include adjacent occupied blocks on either side")
    args = parser.parse_args()
    if args.occupied_words is not None and args.notes is None:
        parser.error("--occupied-words requires --notes")
    if args.neighbor_blocks < 0:
        parser.error("--neighbor-blocks must be nonnegative")
    print("Sampling subtotal model only. Sizes and cost estimates cover the BEEP opening.")
    for notes in [args.notes] if args.notes else PAYMENTS:
        default_words, minimum_log = PAYMENTS[notes]
        words = default_words if args.occupied_words is None else args.occupied_words
        for offset in range(-args.neighbor_blocks, args.neighbor_blocks + 1):
            occupied = words + offset * BLOCK
            if not 0 < occupied <= (1 << 18) - PAD_WORDS:
                parser.error("sweep occupancy falls outside the supported packed domains")
            print(f"\n{notes}×{notes} payment")
            report(occupied, minimum_log)


if __name__ == "__main__":
    main()
