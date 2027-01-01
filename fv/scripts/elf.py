"""ELF64 checks shared by the release and regression artifact binders."""

import os
import re
import struct
import subprocess


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def readelf(path, *options):
    result = subprocess.run(["readelf", "--wide", *options, path], capture_output=True,
                            text=True, env={**os.environ, "LC_ALL": "C"}, check=True)
    require(not result.stderr, result.stderr.strip())
    return result.stdout


def symbol(records, names, kind="FUNC", visibility="DEFAULT", binding="LOCAL"):
    matches = [fields for fields in records if fields and fields[-1] in names]
    require(len(matches) == 1, f"missing or ambiguous symbol in {sorted(names)}")
    _, value, size, typ, bind, vis, index, name = matches[0]
    require((typ, bind, vis) == (kind, binding, visibility) and index.isdecimal(),
            f"unexpected symbol type or section for {name}")
    return name, int(value, 16), int(size), int(index)


class Callers:
    """Distinguish same-named local functions by their linked code ranges."""

    def __init__(self, records):
        self.by_name = {}
        for row in records:
            if len(row) == 8 and row[3] == "FUNC" and row[6].isdigit():
                self.by_name.setdefault(row[7], []).append(row)

    def identify(self, name, pc, size, kind):
        rows = self.by_name.get(name, ())
        matches = [r for r in rows if int(r[1], 16) <= pc and pc + size <= int(r[1], 16) + int(r[2])]
        require(len(matches) == 1, f"missing or ambiguous caller for {pc:#x} in {name}")
        row = matches[0]
        start = int(row[1], 16)
        site = {"caller": name, "offset": pc - start, "kind": kind}
        if len(rows) > 1:
            site["caller_start"] = start
        return row, site

    def resolve(self, site):
        rows = self.by_name.get(site["caller"], ())
        if "caller_start" in site:
            rows = [r for r in rows if int(r[1], 16) == site["caller_start"]]
        require(len(rows) == 1, f"missing or ambiguous caller {site['caller']}")
        return rows[0]


class Image:
    """File-backed regions in this Linux PIE build, before loader relocations."""

    def __init__(self, path, *, arm=False):
        self.page = 65536 if arm else 4096
        self.data = path.read_bytes()
        ident, typ, machine, ver, _, ph, sh, flags, ehsize, phsize, nph, shsize, nsh, names = (
            struct.unpack_from("<16sHHIQQQIHHHHHH", self.data)
        )
        require(ident[:9] == b"\x7fELF\x02\x01\x01\x00\x00" and
                (typ, machine, ver, flags, ehsize, phsize, shsize) == (3, 183 if arm else 62, 1, 0, 64, 56, 64),
                "unexpected architecture or header in little-endian SysV ELF64 ET_DYN")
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
                        and base + memsz <= 2**64 and align == self.page
                        and (base - off) % align == 0, "invalid PT_LOAD")
                self.loads.append((base, off, filesz, memsz, perms))
        loader = b"/lib/ld-linux-aarch64.so.1\0" if arm else b"/lib64/ld-linux-x86-64.so.2\0"
        require(interpreters == [loader], "unexpected Linux interpreter")
        self.symbols = [line.split() for line in readelf(path, "--symbols").splitlines()]
        self.relocs = relocations(path, arm)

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
        flags, permissions = {"code": (6, 5), "got": (3, 6), "constant": (0x32, 4),
                              "arm_plt": (0x20000006, 5)}[region]
        require(kind == 1 and attrs == flags
                and va <= address and address + size <= va + length,
                "range outside the expected allocated PROGBITS section")
        # A second load overlapping even part of a page could replace the bytes.
        first, last = address // self.page, (address + size - 1) // self.page
        mappings = [(base, off, filesz, perms) for base, off, filesz, memsz, perms in self.loads
                    if memsz and base // self.page <= last and first <= (base + memsz - 1) // self.page]
        require(len(mappings) == 1, "missing or ambiguous PT_LOAD")
        base, off, filesz, perms = mappings[0]
        require(perms == permissions and base <= address and address + size <= base + filesz,
                "range outside the expected file-backed PT_LOAD")
        require(off + address - base == offset + address - va, "section and PT_LOAD disagree")
        return off + address - base

    def region(self, spec, kind="FUNC", visibility="DEFAULT", binding="LOCAL"):
        name, va, size, index = symbol(self.symbols, {spec["symbol"]}, kind, visibility, binding)
        require(size == spec["size"], f"unexpected size for {name}")
        off = self.offset(va, size, index, "constant" if kind == "OBJECT" else "code")
        return va, off, self.data[off:off + size]

    def overlapping(self, start, size):
        return [r for r in self.relocs if r[0] < start + size and start < r[0] + 8]


def relocations(path, arm):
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
    prefix = "R_AARCH64_" if arm else "R_X86_64_"
    records = []
    for target, info, kind, details in entries:
        require(kind in {prefix + k for k in ("RELATIVE", "GLOB_DAT", "JUMP_SLOT")},
                f"unsupported relocation {kind}")
        records.append((int(target, 16), int(info, 16), kind, details.split()))
    return records


def relative(code, base, offset, opcode):
    """Resolve signed rel32 or RIP + disp32 from the following instruction."""
    end = offset + len(opcode) + 4
    require(0 <= offset and end <= len(code) and code.startswith(opcode, offset),
            f"unexpected opcode at {base + offset:#x}")
    return base + end + struct.unpack_from("<i", code, end - 4)[0]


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


def hinoki_name(backend, name):
    """The PCLMUL-only profile selects a different Hinoki codegen unit count."""
    if backend == "pclmul":
        return name.replace("Cskr3Xpfiv2qv_6hinoki", "Cskken3HrIfaU_6hinoki")
    return name


def branch(code, pc, link):
    require(len(code) == 4, "truncated AArch64 branch")
    word = int.from_bytes(code, "little")
    require(word >> 26 == (37 if link else 5), "expected AArch64 direct branch")
    return pc + 4 * ((word & 0x1ffffff) - (word & 0x2000000))


def disassembly(path, arm):
    cmd = ["llvm-objdump" if arm else "objdump", "-d", "--no-show-raw-insn"]
    return subprocess.check_output([*cmd, path], text=True, env={**os.environ, "LC_ALL": "C"}).splitlines()


def direct_sites(listing, image, arm, target):
    """Use disassembly for discovery, then resolve each branch from mapped bytes."""
    names = {f[7]: f for f in image.symbols if len(f) == 8 and f[3] == "FUNC" and f[6].isdigit()}
    sites = []
    caller = None
    for line in listing:
        if line.endswith(">:"):
            caller = line.split("<", 1)[1][:-2]
            continue
        if not line.endswith(" <" + target[0] + ">"):
            continue
        m = re.fullmatch(r"\s*([\da-f]+):\s+(bl|b|callq?|jmpq?)\s+(?:0x)?([\da-f]+)\s+<[^>]+>", line)
        require(m and caller in names, f"unclassified reference {line}")
        pc, ins, dst = int(m[1], 16), m[2], int(m[3], 16)
        row = names[caller]
        start, end = int(row[1], 16), int(row[1], 16) + int(row[2])
        size = 4 if arm else 5
        require(start <= pc and pc + size <= end, "call outside caller symbol")
        offset = image.offset(pc, size, int(row[6]))
        require(not image.overlapping(pc, size), "relocation overlaps direct branch")
        code = image.data[offset:offset+size]
        link = ins in ("call", "callq", "bl")
        resolved = branch(code, pc, link) if arm else relative(code, pc, 0, b"\xe8" if link else b"\xe9")
        require(resolved == dst == target[1], "direct call target differs")
        sites.append({"caller": caller, "offset": pc-start, "kind": "call" if link else "tail"})
    require(sites, "no direct caller found")
    return sites
