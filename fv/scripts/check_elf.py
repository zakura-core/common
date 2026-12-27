#!/usr/bin/env python3
"""Bind Lean statements to an unstripped Hinoki ELF.

Both release builds bind the inlined prover row from the mask return
through the call to accumulate_shifted. The evaluated mask is an input.
The dot product, outer protocol, loader and libc remain separate obligations.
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


# Only these hardcoded identifiers can enter generated Lean terms.
BACKENDS = {"avx2": ("Hinoki", 372), "pclmul": ("Hinoki.Pcl", 388)}


class KernelBinding(NamedTuple):
    backend: str
    code: bytes
    call_offset: int
    disp32: int
    slot_offset: int
    basis_offset: int
    basis: bytes
    caller: bytes
    caller_offset: int
    prefix: bytes
    row_start: int
    dot: bytes
    dot_offset: int
    helpers: list[tuple[str, bytes, int]]


def prove_match(leaf, manifest, kernel):
    # Only integer literals from the executable cross into generated Lean code.
    require(manifest["theorem"] == "Hinoki.mulByX_correct", "unexpected proof name")
    source = "import Audit\nset_option maxRecDepth 12000\nset_option maxHeartbeats 2000000\n"
    images = [("Hinoki", leaf)]
    if kernel:
        require(manifest["agreement"] == "Hinoki.Backends.agree", "unexpected agreement theorem")
        require(manifest["family"] == "Hinoki.Family.correct", "unexpected row family theorem")
        ns, _ = BACKENDS[kernel.backend]
        images.extend([(f"{ns}.Kernel", kernel.code), (f"{ns}.Caller", kernel.caller),
                       (f"{ns}.ReducePrefix", kernel.prefix), (f"{ns}.Dot", kernel.dot)])
        if kernel.helpers:
            source += "#check Hinoki.DotHelperCall.correct\n"
        for name, data, distance in kernel.helpers:
            images.append((name, data))
            source += f"example (dot : Isa.W) : {name}.entry dot = dot + {distance} := rfl\n"
            source += f"#check {name}.layout\n"
    for image, code in images:
        literals = ", ".join(map(str, code))
        source += f"example : {image}.image.bytes = [{literals}] := by decide +kernel\n"
    source += "#check Hinoki.mulByX_correct\n"
    if kernel:
        # The slot must match both the relocation and RIP after FF 15 plus
        # the sign-extended disp32. Quantify over the base to allow PIE slides.
        # Preserve raw file order. Lean supplies the little-endian encoding.
        rows = [list(kernel.basis[i:i+16]) for i in range(0, len(kernel.basis), 16)]
        source += f"""
example : Hinoki.Basis.image = {rows} := by decide +kernel
example (base : Isa.W) :
    {ns}.ReducePrefix.entry base = base + {kernel.caller_offset - len(kernel.prefix)} := rfl
example (reduce : Isa.W) :
    {ns}.Dot.entry reduce = reduce + BitVec.ofNat 64 {kernel.dot_offset % (1 << 64)} := rfl
#check Hinoki.MaskDispatch.{kernel.backend}
#check Hinoki.DotDispatch.{kernel.backend}
#check {ns}.Dot.layout
#check {ns}.ReducePrefix.layout
#check {ns}.ReducePrefix.adjacent
example (base : Isa.W) :
    {ns}.BuildRow.entry base = {ns}.ReducePrefix.entry base + {kernel.row_start} := rfl
example (base : Isa.W) :
    {ns}.BuildRow.continuation base =
      {ns}.ReducePrefix.entry base + {len(kernel.prefix) + len(kernel.caller)} := rfl
example (s : Isa.Core.State) : {ns}.InitSetup.mask s = s.reg 2 ++ s.reg 0 := rfl
#check {ns}.BuildRow.correct
#check Hinoki.Family.correct
example (base : Isa.W) : {ns}.Caller.site base = base + {kernel.caller_offset} := rfl
example : Machine.Indirect.displacement ({ns}.Kernel.image.bytes.drop {kernel.call_offset}) =
    some ((BitVec.ofNat 32 {kernel.disp32}).signExtend 64) := by decide +kernel
example (base : Isa.W) :
    {ns}.Call.slot base = base + {kernel.slot_offset} ∧
    base + {kernel.slot_offset} = base + {kernel.call_offset + 6} +
      (BitVec.ofNat 32 {kernel.disp32}).signExtend 64 :=
  ⟨rfl, by rw [BitVec.add_assoc]; rfl⟩
example (base : Isa.W) :
    {ns}.AccumulateShifted.basis base = base - {-kernel.basis_offset} := rfl
#check {ns}.Call.correct
#check Hinoki.Libc.Post
#check {ns}.LinkedBasis.trace
#check {ns}.LinkedBasis.coordinates
#check {ns}.LinkedBasis.correct true
#check {ns}.LinkedBasis.correct false
#check {ns}.ReduceCall.correct
#check Hinoki.Backends.agree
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

    def offset(self, address, size, index, region="code"):
        require(0 < index < len(self.sections), "invalid symbol section")
        _, kind, attrs, va, offset, length = self.sections[index]
        # Section flags and loader permissions are separate ELF fields.
        # The reference .rodata section is ALLOC | MERGE | STRINGS.
        flags, permissions = {"code": (6, 5), "got": (3, 6), "constant": (0x32, 4)}[region]
        require(kind == 1 and attrs == flags
                and va <= address and address + size <= va + length,
                "range outside the expected allocated PROGBITS section")
        # A second load overlapping even part of a page could replace the bytes.
        first, last = address // 4096, (address + size - 1) // 4096
        mappings = [(base, off, filesz, perms) for base, off, filesz, memsz, perms in self.loads
                    if memsz and base // 4096 <= last and first <= (base + memsz - 1) // 4096]
        require(len(mappings) == 1, "missing or ambiguous PT_LOAD")
        base, off, filesz, perms = mappings[0]
        require(perms == permissions and base <= address and address + size <= base + filesz,
                "range outside the expected file-backed PT_LOAD")
        require(off + address - base == offset + address - va, "section and PT_LOAD disagree")
        return off + address - base

    def region(self, spec, kind="FUNC", visibility="DEFAULT"):
        name, va, size, index = symbol(self.symbols, {spec["symbol"]}, kind, visibility)
        require(size == spec["size"], f"unexpected size for {name}")
        off = self.offset(va, size, index, "constant" if kind == "OBJECT" else "code")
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


def guard_dot(elf, spec, ns, source, base, instructions, fixtures):
    """Resolve the mask call and the two later uses from the same reduce symbol."""
    require(spec["theorem"] == f"{ns}.Dot.layout", "unexpected dot layout theorem")
    target, pos, body = elf.region(spec, visibility="HIDDEN")
    sites = spec["call_offsets"]
    require(len(sites) == 3 and sites[0] == 0x71 and sites == sorted(set(sites)),
            "unexpected dot call sites")
    for site in sites:
        require(not elf.overlapping(source + site, 5) and
                relative(instructions, source, site, b"\xe8") == target, "dot call target differs")
        if fixtures is not None:
            fixtures.append((base + site + 1, "dot call target differs"))
    require(not elf.overlapping(target, len(body)), "relocation overlaps dot")
    # The wide build calls a separate helper for each length class.
    helpers = spec["helpers"]
    expected = {0x44: "Hinoki.AddPairs256", 0x4e: "Hinoki.AddPairs128"} if ns == "Hinoki" else {}
    bindings = []
    require([h["call_offset"] for h in helpers] == list(expected), "unexpected dot helper sites")
    for helper in helpers:
        address, file_pos, data = elf.region(helper, visibility="HIDDEN")
        site = helper["call_offset"]
        require(relative(body, target, site, b"\xe8") == address, "dot helper target differs")
        name = expected[site]
        require(helper["theorem"] == f"{name}.layout" and address > target,
                "unexpected helper proof or placement")
        bindings.append((name, data, address - target))
        require(not elf.overlapping(address, len(data)), "relocation overlaps dot helper")
        require(hashlib.sha256(data).hexdigest() == helper["sha256"], "dot helper bytes differ")
        if fixtures is not None:
            fixtures.extend([(pos + site + 1, "dot helper target differs"),
                             (file_pos, "dot helper bytes differ")])
    require(hashlib.sha256(body).hexdigest() == spec["sha256"], "dot bytes differ")
    if fixtures is not None:
        fixtures.append((pos, "dot bytes differ"))
    return body, target - source, bindings


def guard_kernel(elf, spec, va, offset, code, fixtures):
    backend = spec["backend"]
    require(backend in BACKENDS, "unknown release backend")
    ns, expected_size = BACKENDS[backend]
    require(len(code) == expected_size, "backend kernel size differs")
    require(spec["theorem"] == f"{ns}.LinkedBasis.correct" and
            spec["specification"] == "Spec.TracePacking.accumulate", "unexpected kernel proof")
    require(not elf.overlapping(va, len(code)), "relocation overlaps kernel")
    # Resolve the LEA to an immutable object. No relocation may replace
    # even one byte of the mathematical table checked by Lean.
    basis = spec["basis"]
    require(basis["image"] == "Hinoki.Basis.image" and
            basis["coordinates"] == f"{ns}.LinkedBasis.coordinates", "unexpected basis proof")
    visibility = "DEFAULT" if backend == "avx2" else "HIDDEN"
    ptr, pos, table = elf.region(basis, "OBJECT", visibility=visibility)
    lea = basis["lea_offset"]
    require(relative(code, va, lea, b"\x48\x8d\x0d") == ptr, "BASIS address differs")
    require(ptr - va == int(basis["offset"], 16) < 0, "BASIS symbol offset differs")
    require(ptr % 16 == 0 and len(table) == 2064, "BASIS layout differs")
    require(not elf.overlapping(ptr, len(table)), "relocation overlaps BASIS")
    require(hashlib.sha256(table[:2048]).hexdigest() == basis["dual_sha256"], "BASIS dual differs")
    require(hashlib.sha256(table[2048:]).hexdigest() == basis["mask_sha256"], "BASIS mask differs")

    # The loader resolves the indirect call. Check the versioned import
    # requested by this slot, leaving the implementation to a call contract.
    memcpy = spec["memcpy"]
    call = memcpy["call_offset"]
    got = relative(code, va, call, b"\xff\x15")
    require(got - va == int(memcpy["slot_offset"], 16), "memcpy GOT address differs")
    elf.offset(got, 8, elf.section(".got"), "got")
    bindings = elf.overlapping(got, 8)
    require(len(bindings) == 1 and bindings[0][0] == got and bindings[0][2] == "R_X86_64_GLOB_DAT"
            and bindings[0][3] == ["0" * 16, memcpy["import"], "+", "0"], "memcpy GOT binding differs")
    info = bindings[0][1]
    require(any(fields[:8] == [f"{info >> 32}:", "0" * 16, "0", "FUNC", "GLOBAL", "DEFAULT",
                                "UND", memcpy["import"]] for fields in elf.symbols),
            "memcpy is not an undefined function import")

    caller = spec["caller"]
    source, base, instructions = elf.region(caller)
    site = caller["call_offset"]
    require(not elf.overlapping(source + site, 5)
            and relative(instructions, source, site, b"\xe8") == va, "reduce call target differs")
    start, size = caller["setup_offset"], caller["setup_length"]
    require(caller["theorem"] == f"{ns}.ReduceCall.correct" and size == 20
            and start == (418 if backend == "avx2" else 437)
            and start + size == site + 5 and source + start > va,
            "invalid caller proof range")
    require(caller["dot"]["mask_theorem"] == f"Hinoki.MaskDispatch.{backend}",
            "unexpected mask call theorem")
    dot, dot_offset, helpers = guard_dot(elf, caller["dot"], ns, source, base, instructions, fixtures)
    # The row starts where the mask call returns. The RIP-relative LEA
    # before the 128 iterations must select the kernel's immutable table.
    row = caller["build_row"]
    row_start = caller["dot"]["call_offsets"][0] + 5
    require(row["theorem"] == f"{ns}.BuildRow.correct" and row["mask_input"] == "RDX:RAX",
            "unexpected row proof or mask input")
    require(row["start_offset"] == row_start and row["end_offset"] == site + 5,
            "invalid row proof range")
    row_lea = row["basis_lea_offset"]
    require(row_lea == 0x9c and relative(instructions, source, row_lea, b"\x48\x8d\x15") == ptr,
            "row BASIS address differs")
    prefix = instructions[:start]
    require(source > va and caller["prefix"]["theorem"] == f"{ns}.ReducePrefix.layout",
            "unexpected reduce prefix")
    require(not elf.overlapping(source, start), "relocation overlaps reduce prefix")
    require(hashlib.sha256(prefix).hexdigest() == caller["prefix"]["sha256"], "reduce prefix differs")
    setup = instructions[start:start + size]
    require(not elf.overlapping(source + start, size), "relocation overlaps caller")
    require(hashlib.sha256(setup).hexdigest() == caller["setup_sha256"], "caller setup differs")
    require(hashlib.sha256(code).hexdigest() == spec["sha256"], "kernel bytes differ")
    if fixtures is not None:
        # Change the import's RELA addend, leaving the kernel bytes untouched.
        record = struct.pack("<QQq", got, info, 0)
        require(elf.data.count(record) == 1, "expected a unique memcpy relocation fixture")
        fixtures.extend([
            (offset, "kernel bytes differ"),
            # Change the first carry-less product's lane-select immediate.
            (offset + (0xc1 if backend == "avx2" else 0xce), "kernel bytes differ"),
            (offset + call + 2, "memcpy GOT address differs"),
            (offset + lea + 3, "BASIS address differs"),
            (pos + 2047, "BASIS dual differs"),
            (pos + 2048, "BASIS mask differs"),
            (elf.data.index(record) + 16, "memcpy GOT binding differs"),
            (base + row_lea + 3, "row BASIS address differs"),
            # Change the lane immediate in the row loop's first seed square.
            (base + (0xbb if backend == "avx2" else 0xbf), "reduce prefix differs"),
            (base + start - 1, "reduce prefix differs"),
            (base + start + 4, "caller setup differs"),
            (base + site + 1, "reduce call target differs"),
        ])
    return KernelBinding(backend, code, call, int.from_bytes(code[call + 2:call + 6], "little"), got - va,
                         ptr - va, table, setup, source + start - va, prefix, row_start,
                         dot, dot_offset, helpers)


def check(path, manifest, require_kernel=False, fixtures=None, backend=None):
    elf = Image(path)
    name, va, size, index = symbol(elf.symbols, {row["symbol"] for row in manifest["artifacts"]})
    rows = [r for r in manifest["artifacts"] if r["symbol"] == name and r["symbol_size"] == size]
    require(len(rows) == 1, "unknown or ambiguous function size")
    row = rows[0]
    guard = row.get("kernel_guard")
    if require_kernel or backend or row["file"] == "hinoki-self-check":
        require(guard and row["file"] == "hinoki-self-check", "expected a release kernel")
    if guard:
        require(row["release_file"] == f"hinoki-self-check-{guard['backend']}",
                "unexpected release filename in manifest")
    if backend:
        require(guard["backend"] == backend, f"expected {backend} backend")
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


def check_stripped(original, stripped):
    """Compare loader inputs, allowing strip to rewrite section metadata."""
    # The source passed Image and the symbol/relocation checks first. Reject
    # changes to entry point, program headers, segment contents and gaps.
    ph = struct.unpack_from("<Q", original, 32)[0]
    count = struct.unpack_from("<H", original, 56)[0]
    require(ph == 64 and count > 0, "unexpected program header layout")
    end = ph + 56 * count
    for i in range(count):
        _, _, off, _, _, size, _, _ = struct.unpack_from("<IIQQQQQQ", original, ph + 56 * i)
        end = max(end, off + size)
    require(end <= min(len(original), len(stripped)), "truncated program data")
    # ELF64 e_shoff, e_shnum, and e_shstrndx describe the section table.
    # These fields are outside every region consumed by the machine proof.
    for start, stop in [(0, 40), (48, 60), (64, end)]:
        require(original[start:stop] == stripped[start:stop], "stripped program data differs")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("--self-test", action="store_true", help="require changed fixtures to fail")
    parser.add_argument("--require-kernel", action="store_true", help="reject leaf-only diagnostic builds")
    parser.add_argument("--backend", choices=BACKENDS, help="require the specified release backend")
    pair = parser.add_mutually_exclusive_group()
    pair.add_argument("--stripped", type=Path, help="also check this stripped copy of the kernel ELF")
    pair.add_argument("--test-strip", action="store_true", help="strip and check a temporary copy")
    args = parser.parse_args()
    manifest = json.loads((FV / "coverage.json").read_text())
    for backend in BACKENDS:
        if any(p and p.name == f"hinoki-self-check-{backend}" for p in (args.elf, args.stripped)):
            require(args.backend in (None, backend), "backend conflicts with release filename")
            args.backend = backend
    # Keep the same file contents for all readelf passes and the byte comparison.
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "image"
        data = args.elf.read_bytes()
        path.write_bytes(data)
        fixtures = [] if args.self_test else None
        leaf, offset, start, digest, label, kernel = check(path, manifest, args.require_kernel, fixtures, args.backend)
        if kernel and args.self_test:
            other = "pclmul" if kernel.backend == "avx2" else "avx2"
            try:
                check(path, manifest, backend=other)
            except ValueError as exc:
                require(str(exc) == f"expected {other} backend", "unexpected backend rejection")
                print(f"Rejected {kernel.backend} executable in {other} slot")
            else:
                raise ValueError("accepted executable in wrong backend slot")
        if args.stripped or args.test_strip:
            require(kernel, "stripping check requires the kernel proof")
            if args.test_strip:
                candidate = Path(folder) / "stripped"
                subprocess.run(["strip", "--strip-all", "-o", candidate, path], check=True)
            else:
                candidate = args.stripped
            stripped = candidate.read_bytes()
            check_stripped(data, stripped)
            if args.self_test:
                changed = bytearray(stripped)
                changed[offset] ^= 1
                try:
                    check_stripped(data, changed)
                except ValueError as exc:
                    require(str(exc) == "stripped program data differs", "unexpected strip failure")
                    print("Rejected changed code in stripped fixture")
                else:
                    raise ValueError("accepted changed code in stripped fixture")
            print(f"Matched stripped program data sha256={hashlib.sha256(stripped).hexdigest()}")
        prove_match(leaf, manifest, kernel)
        print(f"{label} sha256={digest}")
        print(f"Matched {len(leaf)} bytes at VA {start:#x}, file {offset:#x} "
              f"to Hinoki.image.bytes for {manifest['theorem']}")
        if kernel:
            ns, _ = BACKENDS[kernel.backend]
            print(f"Verified release backend {kernel.backend}")
            print(f"Matched {len(kernel.code)} bytes to {ns}.Kernel.image.bytes and checked BASIS, "
                  f"reduce and memcpy linkage. {ns}.Call.slot is at kernel + {kernel.slot_offset:#x}.")
            print(f"Matched {len(kernel.basis)} immutable bytes to Hinoki.Basis.image "
                  f"at kernel - {-kernel.basis_offset:#x}.")
            print(f"{ns}.LinkedBasis.correct covers arbitrary weights and slices with TZCNT or BSF.")
            print(f"Matched {len(kernel.prefix)} earlier bytes in reduce for {ns}.ReducePrefix.layout.")
            print(f"Checked mask call and dispatch via Hinoki.MaskDispatch.{kernel.backend}, "
                  f"two later targets and {len(kernel.dot)} bytes for {ns}.Dot.layout.")
            print(f"Checked length selection via Hinoki.DotDispatch.{kernel.backend}.")
            for name, helper_bytes, _ in kernel.helpers:
                print(f"Matched {len(helper_bytes)} bytes for {name}.layout and checked the helper call.")
            print("Dot product loops and the returned field value still need machine proofs.")
            print(f"Matched {len(kernel.caller)} bytes in reduce to {ns}.Caller.image.bytes "
                  f"at kernel + {kernel.caller_offset:#x} for {ns}.ReduceCall.correct.")
            row_end = len(kernel.prefix) + len(kernel.caller)
            print(f"Bound {ns}.BuildRow.correct in Hinoki.Family.correct to reduce "
                  f"[+{kernel.row_start:#x}, +{row_end:#x}) with the evaluated mask in RDX:RAX.")
            print("Assumes a valid entry, stable mappings, loader resolution and Hinoki.Libc.Post.")
        else:
            print("Leaf only. The surrounding kernel and linkage were not checked.")
        for at, reason in fixtures or ():
            changed = bytearray(data)
            changed[at] ^= 1
            path.write_bytes(changed)
            try:
                check(path, manifest, args.require_kernel, backend=args.backend)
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
