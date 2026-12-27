"""Instantiate the shared Hinoki proofs at the PCLMUL-only layout.

These are source transformations, never proof certificates. Lake checks
the resulting terms from scratch against the second image. The ELF checker
compares the two images with different executables in separate Cargo trees.
"""

from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1] / "Hinoki"
OUT = ROOT / "Pcl"
SHARED = """Prologue Call Copy CopyReturn Entry Load Branch Advance Iteration InspectScan
ClearBit SelectBit Coordinates Nonzero Ordinary Layout Lane Visit Slices
NextRow Epilogue AccumulateShifted LinkedBasis ReduceCall""".split()
DISTINCT = """Kernel Accumulate Product ProductExit ProductStart FromProduct
Contribution Caller Setup StartRow OuterScan""".split()

# Signed RIP-relative displacements and the checked model's witness layout.
CONSTANTS = {
    "0x20e5e4": "0x21ca94", "0x20e608": "0x21cab8",
    "0xd7d60": "0xc5270", "0x30e60a": "0x31caba",
    "0x282a0": "0x3ad90", "0x28ab0": "0x3b5a0",
    "0x100573": "0x1004e4", "0x100588": "0x1004f9",
    "0x8004a": "0x800c2", "0x230": "0x1b0",
    "0x588": "0x4f9", "0x589": "0x4fa",
    "0xffffffffffffff0d": "0xfffffffffffffefd",
    "0x113": "0x123", "313": "329", "372": "388",
}


def specialize(name):
    s = (ROOT / f"{name}.lean").read_text()
    s = re.sub(r"^(namespace|end) Hinoki\b", r"\1 Hinoki.Pcl", s, flags=re.M)
    s = re.sub(r"^import Hinoki\.(\w+)$",
               lambda m: "import Hinoki.Pcl." + m[1] if m[1] in SHARED + DISTINCT else m[0],
               s, flags=re.M)

    # The legacy product and extraction occupy 16 additional bytes.
    def address(m):
        x = m[0]
        if x.startswith("0x") and 0x120 <= int(x, 16) <= 0x173:
            return hex(int(x, 16) + 16)
        return CONSTANTS.get(x, x)

    s = re.sub(r"\b(?:0x[0-9a-f]+|313|372)\b", address, s)
    s = s.replace("AVX2", "PCLMUL-only")
    if name == "Coordinates":
        s = s.replace("R9:R10", "R10:R9")
        s = s.replace("s.reg 9 ++ s.reg 10", "s.reg 10 ++ s.reg 9")
    if name == "ReduceCall":
        s = s.replace("Scan.run bmi1 15", "Scan.run bmi1 14").replace("u (j+4)", "u (j+3)")
    return f"-- Generated from Hinoki/{name}.lean by scripts/specialize_pcl.py.\n" + s


def generate(check=False):
    ignored = {line for line in (OUT / ".gitignore").read_text().splitlines()
               if line and not line.startswith("#")}
    if ignored != {f"/{name}.lean" for name in SHARED}:
        raise ValueError("Keep Hinoki/Pcl/.gitignore in sync with generated modules")
    for name in SHARED:
        path = OUT / f"{name}.lean"
        expected = specialize(name)
        if path.exists() and path.read_text() == expected:
            continue
        if check:
            raise ValueError(f"Run python3 scripts/bootstrap.py to refresh {path}")
        path.write_text(expected)


if __name__ == "__main__":
    generate()
