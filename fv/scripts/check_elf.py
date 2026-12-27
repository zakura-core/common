#!/usr/bin/env python3
"""Bind the Hinoki leaf's Lean bytes to an unstripped diagnostic ELF.

GNU readelf supplies symbol and dynamic relocation records. The artifact
digests identify reference builds. Rebuilds can move the function because
the leaf has neither PC-relative operands nor external targets.
"""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import struct
import subprocess
import tempfile

FV = Path(__file__).resolve().parents[1]


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def prove_match(code, manifest):
    # The ELF supplies only byte literals to Lean. The audited statement
    # uses Hinoki.image.In, which refers to this exact image.bytes field.
    require(manifest["theorem"] == "Hinoki.mulByX_correct", "unexpected proof name")
    literals = ", ".join(map(str, code))
    source = f"""import Audit
example : Hinoki.image.bytes = [{literals}] := by decide +kernel
#check Hinoki.mulByX_correct
"""
    subprocess.run(["lake", "env", "lean", "--stdin"], input=source,
                   cwd=FV, text=True, check=True)


def readelf(path, *options):
    result = subprocess.run(["readelf", "--wide", *options, path], capture_output=True,
                            text=True, env={**os.environ, "LC_ALL": "C"}, check=True)
    require(not result.stderr, result.stderr.strip())
    return result.stdout


def symbol(path, artifacts):
    names = {row["symbol"] for row in artifacts}
    records = (line.split() for line in readelf(path, "--symbols").splitlines())
    matches = [fields for fields in records if fields and fields[-1] in names]
    require(len(matches) == 1, "missing or ambiguous accumulate_shifted symbol")
    _, value, size, kind, bind, vis, index, name = matches[0]
    require((kind, bind, vis) == ("FUNC", "LOCAL", "DEFAULT") and index.isdecimal(),
            "unexpected symbol type or section")
    rows = [row for row in artifacts if row["symbol"] == name and row["symbol_size"] == int(size)]
    require(len(rows) == 1, "unknown or ambiguous function size")
    return rows[0], int(value, 16), int(index)


def map_function(data, address, size, index):
    # ELF64_Ehdr and ELF64_Phdr, restricted to this Linux PIE build shape.
    ident, typ, machine, ver, _, ph, sh, flags, ehsize, phsize, nph, shsize, nsh, _ = (
        struct.unpack_from("<16sHHIQQQIHHHHHH", data)
    )
    require(ident[:9] == b"\x7fELF\x02\x01\x01\x00\x00" and
            (typ, machine, ver, flags, ehsize, phsize, shsize) == (3, 62, 1, 0, 64, 56, 64),
            "expected x86-64 little-endian SysV ELF64 ET_DYN")
    require(0 < index < nsh, "invalid symbol section")
    _, kind, attrs, va, offset, length = struct.unpack_from("<IIQQQQ", data, sh + index * shsize)
    require(kind == 1 and attrs == 6 and va <= address and address + size <= va + length,
            "symbol outside an allocated executable PROGBITS section")
    mappings = []
    interpreters = []
    for i in range(nph):
        kind, perms, off, base, _, filesz, memsz, align = struct.unpack_from(
            "<IIQQQQQQ", data, ph + i * phsize)
        if kind == 3:  # PT_INTERP
            interpreters.append(data[off:off + filesz])
        if kind != 1:  # PT_LOAD
            continue
        require(filesz <= memsz and off + filesz <= len(data) and base + memsz <= 2**64
                and align == 4096 and (base - off) % align == 0, "invalid PT_LOAD")
        # A second load of even part of the same page could replace these bytes.
        first, last = address // align, (address + size - 1) // align
        if memsz and base // align <= last and first <= (base + memsz - 1) // align:
            mappings.append((base, off, filesz, perms))
    require(interpreters == [b"/lib64/ld-linux-x86-64.so.2\0"], "unexpected Linux interpreter")
    require(len(mappings) == 1, "missing or ambiguous PT_LOAD")
    base, off, filesz, perms = mappings[0]
    require(perms == 5 and base <= address and address + size <= base + filesz,
            "function is not in a file-backed RX load")
    require(off + address - base == offset + address - va, "section and PT_LOAD disagree")
    return off + address - base


def check_relocations(path, start, end):
    # Read the loader's relocation tables (DT_RELA and DT_JMPREL), even if
    # relocation section headers were removed. All supported writes are 8 bytes.
    listing = readelf(path, "--dynamic", "--use-dynamic", "--relocs")
    require(re.search(r"\(FLAGS_1\).*\bPIE\b", listing), "expected PIE")
    require(not re.search(r"\((REL|RELR|TEXTREL)\)", listing), "unexpected relocation format")
    require(re.search(r"\(RELAENT\)\s+24 ", listing) and re.search(r"\(PLTREL\)\s+RELA\b", listing),
            "expected ELF64 RELA records")
    sizes = re.findall(r"\((?:RELASZ|PLTRELSZ)\)\s+(\d+) \(bytes\)", listing)
    entries = re.findall(r"^([0-9a-f]{16})\s+[0-9a-f]{16}\s+(\S+)", listing, re.M)
    require(len(sizes) == 2 and entries and len(entries) * 24 == sum(map(int, sizes)),
            "incomplete dynamic relocation listing")
    for target, kind in entries:
        require(kind in {"R_X86_64_RELATIVE", "R_X86_64_GLOB_DAT", "R_X86_64_JUMP_SLOT"},
                f"unsupported relocation {kind}")
        at = int(target, 16)
        require(at + 8 <= start or end <= at, f"relocation overlaps leaf at {at:#x}")


def check(path, manifest):
    data = path.read_bytes()
    row, va, index = symbol(path, manifest["artifacts"])
    size, delta = row["symbol_size"], manifest["offset"]
    length = manifest["length"]
    require(0 < length and 0 <= delta and delta + length <= size, "leaf outside symbol")
    offset = map_function(data, va, size, index) + delta
    start = va + delta
    check_relocations(path, start, start + length)
    code = data[offset:offset + length]
    require(hashlib.sha256(code).hexdigest() == manifest["code_sha256"],
            f"covered bytes differ at file offset {offset:#x}")
    digest = hashlib.sha256(data).hexdigest()
    exact = digest == row["sha256"]
    if exact:
        require(int(row["symbol_va"], 16) == va and int(row["leaf_file_offset"], 16) == offset,
                "incorrect reference layout in coverage.json")
    return code, offset, start, digest, row["file"] if exact else "unrecorded ELF, leaf only"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("--self-test", action="store_true", help="also check rejection of a changed byte")
    args = parser.parse_args()
    manifest = json.loads((FV / "coverage.json").read_text())
    # Keep the same file contents for all readelf passes and the byte comparison.
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "image"
        path.write_bytes(args.elf.read_bytes())
        code, offset, start, digest, label = check(path, manifest)
        prove_match(code, manifest)
        print(f"{label} sha256={digest}")
        print(f"Matched {len(code)} bytes at VA {start:#x}, file {offset:#x} "
              f"to Hinoki.image.bytes for {manifest['theorem']}")
        if args.self_test:
            with path.open("r+b") as image:
                image.seek(offset)
                image.write(bytes([code[0] ^ 1]))
            try:
                check(path, manifest)
            except ValueError as exc:
                if not str(exc).startswith("covered bytes differ"):
                    raise
                print(f"Rejected changed-byte fixture: {exc}")
            else:
                raise ValueError("accepted changed-byte fixture")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, struct.error, subprocess.CalledProcessError) as exc:
        raise SystemExit(f"ELF check failed: {exc}")
