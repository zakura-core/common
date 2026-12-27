import Isa.Word
/-!
# Micro-operations, common to both architectures

An instruction is translated (`Sem.lean`) to a `Micro`: at most one memory access, parallel
assignments of expressions over the state before the instruction, and the next instruction.
-/
namespace Isa.Core

/-- A symbol: the address of instruction number `i` of the program, or of data block number `j`. -/
inductive Sym where
  | code (i : Nat)
  | data (j : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Locations: general registers 0..15, flags, MXCSR, mask registers, 64-bit lanes of vector registers. -/
abbrev Loc := Nat
def Loc.cf : Loc := 16
def Loc.zf : Loc := 17
def Loc.sf : Loc := 18
def Loc.of : Loc := 19
def Loc.mxcsr : Loc := 20
def Loc.k (n : Nat) : Loc := 24 + n
def Loc.v (n lane : Nat) : Loc := 32 + 8 * n + lane
def Loc.count : Nat := 288

/-- What an expression can read directly. -/
inductive Src where
  | loc (l : Loc)
  | m (i : Nat)          -- word i of the loaded bytes (zero extended)
  | c (v : W)
  deriving DecidableEq, Repr, Inhabited

inductive E where
  | src (s : Src)
  | sym (s : Sym)
  | next                                 -- address of the following instruction
  | op (o : Op) (a b c : E)
  | sel (idx : E) (alts : List Src)      -- alts[idx], 0 if out of range
  deriving DecidableEq, Repr, Inhabited

structure Access where
  addr : E               -- must not read loaded words
  size : Nat             -- bytes; 0 for a prefetch
  align : Nat := 1       -- the access faults unless align divides the address
  load : Bool := false
  store : List E := []   -- words whose first `size` bytes are stored; [] for no store
  deriving DecidableEq, Repr, Inhabited

inductive Next where
  | fall
  | jump (target : E)
  | branch (cond target : E)   -- taken if cond ≠ 0
  deriving DecidableEq, Repr, Inhabited

structure Micro where
  acc : Option Access := none
  sets : List (Loc × E) := []   -- later entries win
  undef : List Loc := []        -- locations left with an unspecified value
  leaks : List E := []          -- operands on which the time may depend
  require : List E := []        -- the instruction faults unless all of these are nonzero
  next : Next := .fall
  deriving DecidableEq, Repr, Inhabited

/-! Shorthands -/
def E.c (v : W) : E := .src (.c v)
def E.nat (n : Nat) : E := .src (.c (BitVec.ofNat 64 n))
def E.reg (l : Loc) : E := .src (.loc l)
def E.m (i : Nat) : E := .src (.m i)
def E.op1 (o : Op) (a : E) : E := .op o a (.c 0) (.c 0)
def E.op2 (o : Op) (a b : E) : E := .op o a b (.c 0)
def E.add (a b : E) : E := .op2 .add a b
def E.sub (a b : E) : E := .op2 .sub a b
def E.and (a b : E) : E := .op2 .and a b
def E.or (a b : E) : E := .op2 .or a b
def E.xor (a b : E) : E := .op2 .xor a b
def E.not (a : E) : E := .xor a (.c (BitVec.allOnes 64))
def E.shl (a : E) (n : Nat) : E := .op2 .shl a (.nat n)
def E.shr (a : E) (n : Nat) : E := .op2 .shr a (.nat n)
def E.ext (a : E) (lo len : Nat) : E := .op1 (.ext lo len) a
def E.mux (c a b : E) : E := .op .mux c a b
/-- The low `w` bits. -/
def E.trunc (a : E) (w : Nat) : E := if w < 64 then a.ext 0 w else a
/-- The low `w` bits, sign extended. -/
def E.sext (a : E) (w : Nat) : E := if w < 64 then .op1 (.sext w) a else a

/-- Column c of an AES state of 16 bytes after ShiftRows and SubBytes, or after their inverses. -/
def E.aesColumn (inv : Bool) (byte : Nat → E) (c : Nat) : E :=
  let row := fun r => (E.op1 (.sbox inv) (byte (4 * ((if inv then c + 4 - r else c + r) % 4) + r))).shl (8 * r)
  (row 0).or ((row 1).or ((row 2).or (row 3)))

end Isa.Core
