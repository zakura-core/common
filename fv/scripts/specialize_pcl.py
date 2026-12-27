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
NextRow Epilogue AccumulateShifted LinkedBasis ReduceCall InitSetup InitNext RowEntry InitLoop RowExample BuildRow""".split()
DISTINCT = """Kernel Accumulate Product ProductExit ProductStart FromProduct
Contribution Caller Setup StartRow OuterScan ReducePrefix InitProduct InitProductDefs InitTail""".split()

# Signed RIP-relative displacements and the checked model's witness layout.
CONSTANTS = {
    "0x180": "0x190", "0x400180": "0x400190", "418": "437",
    "0x18e": "0x1a1", "0x191": "0x1a4", "0x195": "0x1a8", "0x19c": "0x1af",
    "0x1a2": "0x1b5", "0xffffffffffffff0e": "0xfffffffffffffefb",
    "0xffffffffffd9113d": "0xffffffffffef8ffd",
    "0x8899c": "0x1edbcc",
    "0x889c0": "0x1edbf0",
    "0x26eca0": "0x106dd0",
    "0x4889c2": "0x5edbf2",
    "0x191360": "0x2f9230",
    "0x191b70": "0x2f9a40",
    "0x322": "0x345", "0x400322": "0x400345",
    "0x400336": "0x400359",
    "0x336": "0x359",
    "0x337": "0x35a",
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
        if name in ("ReduceCall", "RowEntry", "BuildRow", "InitLoop") and x == "0x120":
            return "0x110"
        if x.startswith("0x") and 0x120 <= int(x, 16) <= 0x173:
            return hex(int(x, 16) + 16)
        return CONSTANTS.get(x, x)

    s = re.sub(r"\b(?:0x[0-9a-f]+|313|372|418)\b", address, s)
    s = s.replace("AVX2", "PCLMUL-only")
    if name == "RowEntry":
        s = s.replace(" + 438", " + 457")
    if name in ("InitLoop", "BuildRow"):
        s = re.sub(r"\b26\b", "28", s)
        s = re.sub(r"\b51\b", "56", s)
    if name in ("InitSetup", "InitLoop"):
        # The legacy loads exchange the mask and cross-term registers.
        # The upper lanes of an SSE destination are preserved.
        s = re.sub(r"(\.v |vec )([01])\b",
                   lambda m: m[1] + str(1 - int(m[2])), s)
        s = s.replace("regs (X86.Vec.setLanes r 2 fun i => if i = 0 then a else b)",
                      "regs [(.v r 0, a), (.v r 1, b)]")
    if name == "Coordinates":
        s = s.replace("R9:R10", "R10:R9")
        s = s.replace("s.reg 9 ++ s.reg 10", "s.reg 10 ++ s.reg 9")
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
