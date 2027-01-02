"""Bind one static x86-64 ELF fixture to the instruction used in the Lean theorem."""

import struct
import subprocess
import tempfile
from pathlib import Path


def entry_code(image):
    """Return the file offset and bytes of the fixture's only executable segment."""
    ident, kind, machine, version, entry, phoff, _, flags, ehsize, phsize, count = (
        struct.unpack_from("<16sHHIQQQIHHH", image)
    )
    if (ident[:9] != b"\x7fELF\x02\x01\x01\0\0" or
            (kind, machine, version, flags, ehsize, phsize) != (2, 62, 1, 0, 64, 56)):
        raise ValueError("expected a static x86-64 ELF64 executable")

    code = None
    pages = []
    for i in range(count):
        typ, perms, off, base, _, size, memsz, align = struct.unpack_from(
            "<IIQQQQQQ", image, phoff + i * phsize)
        if typ in (2, 3):  # PT_DYNAMIC, PT_INTERP
            raise ValueError("unexpected dynamic linking")
        if typ != 1:  # PT_LOAD
            continue
        if (not 0 < size <= memsz or off + size > len(image) or base + memsz > 2**64
                or align != 4096 or (base - off) % align):
            raise ValueError("invalid PT_LOAD")
        first, last = base // align, (base + memsz - 1) // align
        if any(start <= last and first <= end for start, end in pages):
            raise ValueError("overlapping PT_LOAD pages")
        pages.append((first, last))
        if perms & 1:
            if code is not None or perms != 5 or base != entry or size != memsz:
                raise ValueError("expected one read-execute segment starting at the entry point")
            code = off, image[off:off + size]
    if code is None:
        raise ValueError("missing executable PT_LOAD")
    return code


class InstructionMismatch(ValueError):
    """Lean proved that the extracted bytes differ from the theorem input."""


def check_instruction(image):
    offset, code = entry_code(image)
    source = f"""import Kernels.BinaryField.X86.Pclmul
example : Kernels.BinaryField.X86.Pclmul.bytes = {list(code)} := by decide +kernel
"""
    check = subprocess.run(["lean", "--stdin"], input=source, text=True,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if check.returncode and "Tactic `decide` proved that the proposition" in check.stdout:
        raise InstructionMismatch(f"wrong instruction bytes at offset {offset:#x}: {code.hex(' ')}")
    if check.returncode:
        raise RuntimeError(check.stdout)
    return offset


def main():
    with tempfile.TemporaryDirectory() as tmp:
        obj = Path(tmp) / "pclmul.o"
        exe = Path(tmp) / "pclmul"
        subprocess.run(["as", "--64", "-o", obj, "fixtures/pclmul.s"], check=True)
        subprocess.run(["ld", "-m", "elf_x86_64", "-z", "separate-code", "-z", "max-page-size=4096",
                        "--build-id=none", "--entry=pclmul", "-o", exe, obj], check=True)
        image = bytearray(exe.read_bytes())
    offset = check_instruction(image)
    print("Lean checked the complete executable segment against Pclmul.bytes")
    image[offset + 5] ^= 1  # Select the high limb of XMM3.
    try:
        check_instruction(image)
    except InstructionMismatch as error:
        print(f"Rejected the changed lane selector ({error})")
    else:
        raise RuntimeError("accepted the changed lane selector")


if __name__ == "__main__":
    main()
