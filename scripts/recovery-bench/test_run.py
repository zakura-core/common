"""Check the sample contract without a device or Rust build."""

from pathlib import Path
import tempfile
import unittest

from run import read_samples


class Samples(unittest.TestCase):
    def read(self, indices):
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / "prove.csv"
            path.write_text("index,ms,bytes,packed_words\n" + "".join(
                f"{i},1.5,400,65536\n" for i in indices
            ))
            return read_samples(path, 2)

    def test_exclude_only_the_warmup(self):
        self.assertEqual([row["index"] for row in self.read([0, 1, 2])], ["1", "2"])

    def test_require_one_ordered_batch(self):
        for indices in ([0, 1], [1, 2], [0, 1, 1], [0, 2, 1], [0, 1, 2, 3]):
            with self.subTest(indices=indices), self.assertRaises(ValueError):
                self.read(indices)


if __name__ == "__main__":
    unittest.main()
