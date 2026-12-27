#!/usr/bin/env python3
"""Bind Lean statements to an unstripped Hinoki ELF.

The AVX2 self-check also pins the enclosing routine and selected link targets.
Those checks detect stale inputs to the proof. They do not establish the
semantics of the whole routine, its caller, the lazy initializer or libc.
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
from typing import NamedTuple

FV = Path(__file__).resolve().parents[1]


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


class KernelBinding(NamedTuple):
    code: bytes
    call_offset: int
    disp32: int
    slot_offset: int
    basis_offset: int


def prove_match(leaf, manifest, kernel):
    # Only integer literals from the executable cross into generated Lean code.
    require(manifest["theorem"] == "Hinoki.mulByX_correct", "unexpected proof name")
    source = "import Audit\nset_option maxRecDepth 4096\nset_option maxHeartbeats 2000000\n"
    images = [("Hinoki", leaf)]
    if kernel:
        images.append(("Hinoki.Kernel", kernel.code))
    for image, code in images:
        literals = ", ".join(map(str, code))
        source += f"example : {image}.image.bytes = [{literals}] := by decide +kernel\n"
    source += "#check Hinoki.mulByX_correct\n"
    if kernel:
        # The slot must match both the relocation and RIP after FF 15 plus
        # the sign-extended disp32. Quantify over the base to allow PIE slides.
        source += f"""
example : Machine.Indirect.displacement (Hinoki.Kernel.image.bytes.drop {kernel.call_offset}) =
    some ((BitVec.ofNat 32 {kernel.disp32}).signExtend 64) := by decide +kernel
example (base : Isa.W) :
    Hinoki.Call.slot base = base + {kernel.slot_offset} ∧
    base + {kernel.slot_offset} = base + {kernel.call_offset + 6} +
      (BitVec.ofNat 32 {kernel.disp32}).signExtend 64 :=
  ⟨rfl, by rw [BitVec.add_assoc]; rfl⟩
example (base : Isa.W) :
    Hinoki.AccumulateShifted.basis base = base + {kernel.basis_offset} := rfl
#check Hinoki.Call.correct
#check Hinoki.Libc.Post
#check Hinoki.ZeroKernel.correct
#check Hinoki.AccumulateShifted.correct true
#check Hinoki.AccumulateShifted.correct false
"""
    subprocess.run(["lake", "env", "lean", "--stdin"], input=source,
                   cwd=FV, text=True, check=True)


def readelf(path, *options):
    result = subprocess.run(["readelf", "--wide", *options, path], capture_output=True,
                            text=True, env={**os.environ, "LC_ALL": "C"}, check=True)
    require(not result.stderr, result.stderr.strip())
    return result.stdout


def symbol(records, names, kind="FUNC", visibility="DEFAULT"):
    matches = [fields for fields in records if fields and fields[-1] in names]
    require(len(matches) == 1, f"missing or ambiguous symbol in {sorted(names)}")
    _, value, size, typ, bind, vis, index, name = matches[0]
    require((typ, bind, vis) == (kind, "LOCAL", visibility) and index.isdecimal(),
            f"unexpected symbol type or section for {name}")
    return name, int(value, 16), int(size), int(index)


class Image:
    """File-backed regions in this Linux PIE build, before loader relocations."""

    def __init__(self, path):
        self.data = path.read_bytes()
        ident, typ, machine, ver, _, ph, sh, flags, ehsize, phsize, nph, shsize, nsh, names = (
            struct.unpack_from("<16sHHIQQQIHHHHHH", self.data)
        )
        require(ident[:9] == b"\x7fELF\x02\x01\x01\x00\x00" and
                (typ, machine, ver, flags, ehsize, phsize, shsize) == (3, 62, 1, 0, 64, 56, 64),
                "expected x86-64 little-endian SysV ELF64 ET_DYN")
        self.sections = [struct.unpack_from("<IIQQQQ", self.data, sh + i * shsize)
                         for i in range(nsh)]
        require(0 < names < nsh, "invalid section name table")
        _, _, _, _, pos, size = self.sections[names]
        self.names = self.data[pos:pos + size]
        self.loads = []
        interpreters = []
        for i in range(nph):
            kind, perms, off, base, _, filesz, memsz, align = struct.unpack_from(
                "<IIQQQQQQ", self.data, ph + i * phsize)
            if kind == 3:  # PT_INTERP
                interpreters.append(self.data[off:off + filesz])
            if kind == 1:  # PT_LOAD
                require(filesz <= memsz and off + filesz <= len(self.data)
                        and base + memsz <= 2**64 and align == 4096
                        and (base - off) % align == 0, "invalid PT_LOAD")
                self.loads.append((base, off, filesz, memsz, perms))
        require(interpreters == [b"/lib64/ld-linux-x86-64.so.2\0"], "unexpected Linux interpreter")
        self.symbols = [line.split() for line in readelf(path, "--symbols").splitlines()]
        self.relocs = relocations(path)

    def section(self, name):
        matches = [i for i, (pos, *_) in enumerate(self.sections)
                   if self.names.startswith(name.encode() + b"\0", pos)]
        require(len(matches) == 1, f"missing or ambiguous {name}")
        return matches[0]

    def offset(self, address, size, index, writable=False):
        require(0 < index < len(self.sections), "invalid symbol section")
        _, kind, attrs, va, offset, length = self.sections[index]
        require(kind == 1 and attrs == (3 if writable else 6)
                and va <= address and address + size <= va + length,
                "range outside the expected allocated PROGBITS section")
        # A second load overlapping even part of a page could replace the bytes.
        first, last = address // 4096, (address + size - 1) // 4096
        mappings = [(base, off, filesz, perms) for base, off, filesz, memsz, perms in self.loads
                    if memsz and base // 4096 <= last and first <= (base + memsz - 1) // 4096]
        require(len(mappings) == 1, "missing or ambiguous PT_LOAD")
        base, off, filesz, perms = mappings[0]
        require(perms == (6 if writable else 5) and base <= address and address + size <= base + filesz,
                "range outside the expected file-backed PT_LOAD")
        require(off + address - base == offset + address - va, "section and PT_LOAD disagree")
        return off + address - base

    def region(self, spec, kind="FUNC", visibility="DEFAULT"):
        name, va, size, index = symbol(self.symbols, {spec["symbol"]}, kind, visibility)
        require(size == spec["size"], f"unexpected size for {name}")
        off = self.offset(va, size, index, writable=kind == "OBJECT")
        return va, off, self.data[off:off + size]

    def overlapping(self, start, size):
        return [r for r in self.relocs if r[0] < start + size and start < r[0] + 8]


def relocations(path):
    # Read the loader's dynamic tables, including writes straddling a boundary.
    # This check accepts only the three 8-byte relocation forms in these ELFs.
    listing = readelf(path, "--dynamic", "--use-dynamic", "--relocs")
    require(re.search(r"\(FLAGS_1\).*\bPIE\b", listing), "expected PIE")
    require(not re.search(r"\((REL|RELR|TEXTREL)\)", listing), "unexpected relocation format")
    require(re.search(r"\(RELAENT\)\s+24 ", listing) and re.search(r"\(PLTREL\)\s+RELA\b", listing),
            "expected ELF64 RELA records")
    sizes = re.findall(r"\((?:RELASZ|PLTRELSZ)\)\s+(\d+) \(bytes\)", listing)
    entries = re.findall(r"^([0-9a-f]{16})\s+([0-9a-f]{16})\s+(\S+)(.*)$", listing, re.M)
    require(len(sizes) == 2 and entries and len(entries) * 24 == sum(map(int, sizes)),
            "incomplete dynamic relocation listing")
    records = []
    for target, info, kind, details in entries:
        require(kind in {"R_X86_64_RELATIVE", "R_X86_64_GLOB_DAT", "R_X86_64_JUMP_SLOT"},
                f"unsupported relocation {kind}")
        records.append((int(target, 16), int(info, 16), kind, details.split()))
    return records


def relative(code, base, offset, opcode):
    """Resolve signed rel32 or RIP + disp32 from the following instruction."""
    end = offset + len(opcode) + 4
    require(0 <= offset and end <= len(code) and code.startswith(opcode, offset),
            f"unexpected opcode at {base + offset:#x}")
    return base + end + struct.unpack_from("<i", code, end - 4)[0]


def guard_kernel(elf, spec, va, offset, code, fixtures):
    require(spec["theorem"] == "Hinoki.AccumulateShifted.correct" and
            spec["specification"] == "Spec.TracePacking.accumulate", "unexpected kernel proof")
    require(not elf.overlapping(va, len(code)), "relocation overlaps kernel")
    # BASIS is a LazyLock. The file contains its *initial* state, including
    # one relative relocation to TraceBasis::new, not a table of dual weights.
    basis = spec["basis"]
    ptr, pos, initial = elf.region(basis, "OBJECT")
    lea = basis["lea_offset"]
    require(relative(code, va, lea, b"\x48\x8d\x0d") == ptr, "BASIS address differs")
    require(ptr - va == int(basis["offset"], 16), "BASIS symbol offset differs")
    require(ptr % 16 == 0 and hashlib.sha256(initial).hexdigest() == basis["sha256"],
            "BASIS initial data differs")
    init = basis["initializer"]
    init_va, init_off, body = elf.region(init)
    require(elf.overlapping(ptr, len(initial)) ==
            [(ptr, 8, "R_X86_64_RELATIVE", [f"{init_va:x}"])], "BASIS initializer binding differs")
    require(not elf.overlapping(init_va, len(body)) and hashlib.sha256(body).hexdigest() == init["sha256"],
            "BASIS initializer code differs")

    # The loader resolves the indirect call. Check the versioned import
    # requested by this slot, leaving the implementation to a call contract.
    memcpy = spec["memcpy"]
    call = memcpy["call_offset"]
    got = relative(code, va, call, b"\xff\x15")
    require(got - va == int(memcpy["slot_offset"], 16), "memcpy GOT address differs")
    elf.offset(got, 8, elf.section(".got"), writable=True)
    bindings = elf.overlapping(got, 8)
    require(len(bindings) == 1 and bindings[0][0] == got and bindings[0][2] == "R_X86_64_GLOB_DAT"
            and bindings[0][3] == ["0" * 16, memcpy["import"], "+", "0"], "memcpy GOT binding differs")
    info = bindings[0][1]
    require(any(fields[:8] == [f"{info >> 32}:", "0" * 16, "0", "FUNC", "GLOBAL", "DEFAULT",
                                "UND", memcpy["import"]] for fields in elf.symbols),
            "memcpy is not an undefined function import")

    caller = spec["caller"]
    source, base, instructions = elf.region(caller, visibility="HIDDEN")
    site = caller["call_offset"]
    require(not elf.overlapping(source + site, 5)
            and relative(instructions, source, site, b"\xe8") == va, "reduce call target differs")
    require(hashlib.sha256(code).hexdigest() == spec["sha256"], "kernel bytes differ")
    if fixtures is not None:
        # Change the import's RELA addend, leaving the kernel bytes untouched.
        record = struct.pack("<QQq", got, info, 0)
        require(elf.data.count(record) == 1, "expected a unique memcpy relocation fixture")
        fixtures.extend([
            (offset, "kernel bytes differ"),
            (offset + call + 2, "memcpy GOT address differs"),
            (offset + lea + 3, "BASIS address differs"),
            (pos + 16, "BASIS initial data differs"),
            (init_off, "BASIS initializer code differs"),
            (elf.data.index(record) + 16, "memcpy GOT binding differs"),
            (base + site + 1, "reduce call target differs"),
        ])
    return KernelBinding(code, call, int.from_bytes(code[call + 2:call + 6], "little"), got - va, ptr - va)


def check(path, manifest, require_kernel=False, fixtures=None):
    elf = Image(path)
    name, va, size, index = symbol(elf.symbols, {row["symbol"] for row in manifest["artifacts"]})
    rows = [r for r in manifest["artifacts"] if r["symbol"] == name and r["symbol_size"] == size]
    require(len(rows) == 1, "unknown or ambiguous function size")
    row = rows[0]
    guard = row.get("kernel_guard")
    if require_kernel:
        require(guard and row["file"] == "hinoki-self-check" and size == 372,
                "expected the AVX2 hinoki-self-check kernel")
    delta, length = manifest["offset"], manifest["length"]
    require(0 < length and 0 <= delta and delta + length <= size, "leaf outside symbol")
    base = elf.offset(va, size, index)
    start, offset = va + delta, base + delta
    require(not elf.overlapping(start, length), "relocation overlaps leaf")
    code = elf.data[offset:offset + length]
    require(hashlib.sha256(code).hexdigest() == manifest["code_sha256"],
            f"covered bytes differ at file offset {offset:#x}")
    if fixtures is not None:
        fixtures.append((offset, "covered bytes differ"))
    kernel = None
    if guard:
        kernel = guard_kernel(elf, guard, va, base, elf.data[base:base + size], fixtures)
    digest = hashlib.sha256(elf.data).hexdigest()
    exact = digest == row["sha256"]
    if exact:
        require(int(row["symbol_va"], 16) == va and int(row["leaf_file_offset"], 16) == offset,
                "incorrect reference layout in coverage.json")
    return code, offset, start, digest, row["file"] if exact else "unrecorded ELF", kernel


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("--self-test", action="store_true", help="require changed fixtures to fail")
    parser.add_argument("--require-kernel", action="store_true", help="require the AVX2 self-check layout")
    args = parser.parse_args()
    manifest = json.loads((FV / "coverage.json").read_text())
    # Keep the same file contents for all readelf passes and the byte comparison.
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "image"
        data = args.elf.read_bytes()
        path.write_bytes(data)
        fixtures = [] if args.self_test else None
        leaf, offset, start, digest, label, kernel = check(path, manifest, args.require_kernel, fixtures)
        prove_match(leaf, manifest, kernel)
        print(f"{label} sha256={digest}")
        print(f"Matched {len(leaf)} bytes at VA {start:#x}, file {offset:#x} "
              f"to Hinoki.image.bytes for {manifest['theorem']}")
        if kernel:
            print(f"Matched {len(kernel.code)} bytes to Hinoki.Kernel.image.bytes and checked BASIS, "
                  f"reduce and memcpy linkage. Hinoki.Call.slot is at kernel + {kernel.slot_offset:#x}.")
            print(f"Hinoki.AccumulateShifted.correct covers arbitrary weights and slices with "
                  f"TZCNT or BSF, using the table at kernel + {kernel.basis_offset:#x}.")
            print("Assumes a valid entry, loader resolution and Hinoki.Libc.Post. "
                  "The initialized table contents remain a caller obligation.")
        else:
            print("Leaf only. The surrounding kernel and linkage were not checked.")
        for at, reason in fixtures or ():
            changed = bytearray(data)
            changed[at] ^= 1
            path.write_bytes(changed)
            try:
                check(path, manifest, args.require_kernel)
            except ValueError as exc:
                if not str(exc).startswith(reason):
                    raise
                print(f"Rejected changed fixture at file {at:#x}: {exc}")
            else:
                raise ValueError(f"accepted changed fixture at file {at:#x}")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, struct.error, subprocess.CalledProcessError) as exc:
        raise SystemExit(f"ELF check failed: {exc}")
