"""Wallet replay must reach every signing path, even if every file was read."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from pq_eval import check_wallet_paths


class WalletReplay(unittest.TestCase):
    def test_requires_completed_shared_pczt(self):
        other = """completed individual_external 21
completed individual_pczt 21
completed shared_external 4
50 inputs passed in 1.4s
"""
        for count in ("", "completed shared_pczt 0"):
            with self.assertRaisesRegex(ValueError, "shared_pczt"):
                check_wallet_paths(other + count)
        check_wallet_paths(other + "completed shared_pczt 4")
