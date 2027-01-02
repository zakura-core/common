import Isa.Micro
import Isa.X86.Syntax
import Isa.A64.Syntax
/-!
# Instructions and programs of both architectures

Operands are in Intel order (destination first), whatever the syntax of the source file.  AArch64 instructions carry their
registers themselves and use operands for addresses of code and data only.
-/
namespace Isa.Core
open X86

structure MemOp where
  base : Option Nat := none
  index : Option (Nat × Nat) := none   -- register, scale
  sym : Option Sym := none             -- rip-relative reference to a symbol
  disp : W := 0
  size : Nat := 0                      -- bytes, where the text fixes it (else 0)
  bcast : Bool := false                -- {1toN}
  rel : Bool := false                  -- disp counts from the following instruction (on AArch64 too); then no base, index or symbol
  deriving DecidableEq, Repr, Inhabited

inductive Operand where
  | r (n bits : Nat)      -- rax=0 rcx=1 rdx=2 rbx=3 rsp=4 rbp=5 rsi=6 rdi=7 r8..r15; bits 64, 32, 16, 8;
                          -- 16..19 with 8 bits: ah ch dh bh
  | v (n bits : Nat)      -- bits 128, 256, 512
  | k (n : Nat)
  | imm (v : W)           -- sign extended
  | mem (m : MemOp)
  | label (s : Sym)
  | rel (d : W)           -- the address d bytes from the following instruction
  deriving DecidableEq, Repr, Inhabited

/-- The effective address: symbol or following instruction + base + index * scale + displacement. -/
def MemOp.addr (m : MemOp) : E :=
  let d : E := match m.sym with
    | some s => .add (.sym s) (.c m.disp)
    | none => if m.rel then .add .next (.c m.disp) else .c m.disp
  let b : E := match m.base with
    | some r => .add (.reg r) d
    | none => d
  match m.index with
  | some (r, 1) => .add (.reg r) b
  | some (r, s) => .add (.op2 .mul (.reg r) (.nat s)) b
  | none => b

/-- The address that a direct jump names. -/
def Operand.target : Operand → Option E
  | .label s => some (.sym s)
  | .rel d => some (.add .next (.c d))
  | _ => none

inductive Mn where
  | s (m : SMn)
  | v (m : VMn)
  | a (i : A64.Ins)        -- an AArch64 instruction (`A64/Syntax.lean`)
  | micro (μ : Micro)      -- a form that is not listed here, given by its meaning; what it leaks has to be in μ.leaks
  deriving DecidableEq, Repr, Inhabited

/-- What an observer of timing may be shown besides the addresses of instructions and accesses; Observer.lean defines each rule. -/
inductive LeakRule where
  | reload | prefetch | bitMask | accessMask | predicate | vectorMul | stringStore | division | urshr | dot
  | fmov | shiftCount | highHalves | pushed | branch
  deriving DecidableEq, Repr, Inhabited

abbrev Observer := List LeakRule

/-- The observer of an instruction that names none. -/
def Observer.standard : Observer := [.reload, .prefetch, .bitMask, .accessMask, .predicate, .vectorMul, .stringStore, .division, .urshr, .dot]

structure Instr where
  mn : Mn
  ops : List Operand := []
  mask : Nat := 0          -- {k1}..{k7}; 0 for none
  zero : Bool := false     -- {z}
  forPublic : Bool := false  -- the text says that this code handles public data only
  evex : Bool := false       -- the text asks for the EVEX encoding (no meaning reads it)
  vex : Bool := false        -- the text asks for the VEX encoding (AVX-IFMA's vpmadd52; no meaning reads it)
  sees : Observer := .standard
  deriving DecidableEq, Repr, Inhabited

/-- Read-only data: little-endian words; `size` bytes count; the start is aligned to `align`. -/
structure Data where
  align : Nat
  size : Nat
  words : List W
  deriving DecidableEq, Repr, Inhabited

structure Program where
  code : List Instr
  data : List Data
  labels : List (String × Nat)   -- names of code labels (for statements and messages)
  deriving Repr, Inhabited

def Instr.seenBy (o : Observer) (i : Instr) : Instr := { i with sees := o }
def Program.seenBy (o : Observer) (p : Program) : Program := { p with code := p.code.map (·.seenBy o) }

end Isa.Core
