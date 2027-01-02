import Isa.Word
/-!
# Syntax of the AArch64 subset

An instruction of the 64-bit Arm architecture as the parser (`A64/Parse.lean`) finds it in the text, with
aliases resolved to the instructions that they stand for.  Symbols are not part of it: a branch or an address of a
symbol keeps the symbol in the operands of `Core.Instr` (`.label` or `.mem` with `sym`), as x86 code does, so
that programs of both kinds are relocated alike.  `X86/Micro.lean` and `Sem.lean` say what the registers and the
instructions are in the common machine.
-/
namespace Isa.A64

/-- General registers: 0 .. 30; 31 is the zero register, 32 the stack pointer. -/
abbrev Reg := Nat

def zr : Reg := 31
def sp : Reg := 32

inductive Shift where
  | lsl | lsr | asr | ror
  deriving DecidableEq, Repr, Inhabited

inductive Extend where
  | uxtb | uxth | uxtw | uxtx | sxtb | sxth | sxtw | sxtx
  deriving DecidableEq, Repr, Inhabited

/-- The second source of an arithmetic or logical instruction. -/
inductive Src where
  | imm (v : W)                           -- the value, with its shift or bit pattern decoded
  | reg (m : Reg) (s : Shift) (k : Nat)   -- a register shifted by a constant
  | ext (m : Reg) (e : Extend) (k : Nat)  -- a register extended, then shifted left by k (at most 4)
  deriving DecidableEq, Repr, Inhabited

inductive Cond where
  | eq | ne | cs | cc | mi | pl | vs | vc | hi | ls | ge | lt | gt | le | al | nv
  deriving DecidableEq, Repr, Inhabited

/-- A memory address: a base register (or sp) and an offset, written back before or after the access, or a
base and a second register, extended and scaled. -/
inductive Addr where
  | off (n : Reg) (d : Int)
  | pre (n : Reg) (d : Int)
  | post (n : Reg) (d : Int)
  | idx (n m : Reg) (e : Extend) (k : Nat)
  deriving DecidableEq, Repr, Inhabited

inductive Logic where
  | and | orr | eor
  deriving DecidableEq, Repr, Inhabited

inductive Bfm where
  | sbfm | bfm | ubfm
  deriving DecidableEq, Repr, Inhabited

inductive CselOp where
  | csel | csinc | csinv | csneg
  deriving DecidableEq, Repr, Inhabited

inductive Unary where
  | clz | rbit | rev | rev16 | rev32
  deriving DecidableEq, Repr, Inhabited

inductive MovW where
  | movz | movn | movk
  deriving DecidableEq, Repr, Inhabited

/-- System registers that the code may read or write. -/
inductive SysReg where
  | nzcv | fpcr | fpsr | dit
  deriving DecidableEq, Repr, Inhabited

/-- Barriers: `sb`, `dsb nsh`, `isb`. -/
inductive Barrier where
  | sb | dsb | isb
  deriving DecidableEq, Repr, Inhabited

/-- A vector arrangement: elements of `esize` bits, `count` of them (64 or 128 bits in all). -/
structure Arr where
  esize : Nat
  count : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Vector instructions with three operands of one arrangement. -/
inductive V3 where
  | add | sub | mul | mla | mls | and | orr | eor | bic | orn | bsl | bit | bif
  | cmeq | cmhi | cmhs | cmgt | cmge | cmtst | ushl | sshl | srshl | addp
  | zip1 | zip2 | uzp1 | uzp2 | trn1 | trn2
  | fadd | fsub | fmul | fmla | fmls
  | sqdmulh | sqrdmulh | uhadd | umax | umin
  deriving DecidableEq, Repr, Inhabited

/-- Widening instructions: the destination has elements twice as wide as the sources; the `2` forms read the
upper halves of the sources. `*w` forms have a wide first source. -/
inductive VLong where
  | umull | smull | umlal | smlal | umlsl | smlsl | uaddl | saddl | usubl | ssubl | uaddw | saddw | usubw | ssubw
  deriving DecidableEq, Repr, Inhabited

/-- Shifts by a constant. `ushll`, `sshll` widen (uxtl, sxtl: by 0); `shrn` narrows. -/
inductive VShift where
  | shl | ushr | sshr | usra | ssra | sli | sri | ushll | sshll | shrn | srsra | rshrn | urshr
  deriving DecidableEq, Repr, Inhabited

inductive VUnary where
  | neg | not | rev64 | rev32 | rev16 | xtn | cmeq0 | cmlt0 | cmge0 | cmgt0 | uaddlp | uadalp | fneg | abs | cnt
  deriving DecidableEq, Repr, Inhabited

inductive VAcross where
  | uaddlv | umaxv
  deriving DecidableEq, Repr, Inhabited

/-- The instructions of the SHA3 extension on 128-bit vectors. -/
inductive Sha3 where
  | eor3 | bcax | xar | rax1
  deriving DecidableEq, Repr, Inhabited

/-- The instructions of the SHA512 extension. -/
inductive Sha512 where
  | h | h2 | su0 | su1
  deriving DecidableEq, Repr, Inhabited

/-- In the place of a vector length: any. -/
@[match_pattern] def anyVl : Nat := 1

/-- SVE: vector operations without a predicate (`fadd` and `fsub` on double-precision floating point; the high halves of products on doublewords;
`sqrdmlah` adds to the destination). -/
inductive Z3 where
  | add | sub | mul | fadd | fsub | trn1 | trn2 | zip1 | zip2 | uzp1 | uzp2 | and | orr | eor | bic
  | smulh | umulh | sqrdmulh | sqrdmlah
  deriving DecidableEq, Repr, Inhabited

/-- SVE: operations under a predicate that keep the inactive elements of the destination. `d` is the first source of
`add`, `sub`, `and`, `orr`, `eor`, `mul` and the shifts; `mla` and `fmla` add to it; `neg` and `scvtf` read `n`. -/
inductive ZP where
  | add | sub | mla | mls | fmla | fmls | neg | scvtf | and | orr | eor | mul | lsl | lsr | asr
  deriving DecidableEq, Repr, Inhabited

inductive ZShift where
  | lsl | lsr | asr | ssra | usra
  deriving DecidableEq, Repr, Inhabited

/-- SVE loads of z registers under a predicate: contiguous doublewords, one doubleword or byte to every element, or two
doublewords to every 128 bits. -/
inductive ZLoad where
  | ld1d | ld1rd | ld1rsb | ld1rb | ld1rqd
  deriving DecidableEq, Repr, Inhabited

inductive PLogic where
  | and | bic | orr | eor
  deriving DecidableEq, Repr, Inhabited

inductive Ins where
  | nop
  | udf
  | movw (op : MovW) (sf : Bool) (d : Reg) (imm : Nat) (hw : Nat)
  | addsub (sub setf sf : Bool) (d n : Reg) (b : Src)
  | adcsbc (sub setf sf : Bool) (d n m : Reg)
  | logic (op : Logic) (setf inv sf : Bool) (d n : Reg) (b : Src)
  | bitfield (op : Bfm) (sf : Bool) (d n : Reg) (immr imms : Nat)
  | extr (sf : Bool) (d n m : Reg) (lsb : Nat)
  | shiftv (s : Shift) (sf : Bool) (d n m : Reg)
  | madd (sub sf : Bool) (d n m a : Reg)
  | maddl (signed sub : Bool) (d n m a : Reg)
  | mulh (signed : Bool) (d n m : Reg)
  | csel (op : CselOp) (sf : Bool) (d n m : Reg) (c : Cond)
  | ccmp (neg sf : Bool) (n : Reg) (b : Src) (nzcv : Nat) (c : Cond)
  | unary (op : Unary) (sf : Bool) (d n : Reg)
  | ld (bytes : Nat) (signed sf : Bool) (t : Reg) (a : Addr)
  | st (bytes : Nat) (t : Reg) (a : Addr)
  | ldp (bytes : Nat) (t1 t2 : Reg) (a : Addr)
  | ldpsw (t1 t2 : Reg) (a : Addr)                      -- two words, sign extended
  | stp (bytes : Nat) (t1 t2 : Reg) (a : Addr)
  | b
  | bl
  | br (link : Bool) (n : Reg)            -- br, blr
  | ret
  | bcond (c : Cond)
  | cbz (nz sf : Bool) (n : Reg)
  | tbz (nz : Bool) (n : Reg) (bit : Nat)
  | adr (d : Reg)                         -- the address of the symbol in the operands
  | adrp (d : Reg)                        -- the start of the page of 4096 bytes that holds that address
  | udiv (sf : Bool) (d n m : Reg)
  | prfm (a : Addr)
  | mrs (d : Reg) (r : SysReg)
  | msr (r : SysReg) (n : Reg)
  | msrImm (r : SysReg) (v : Nat)
  | barrier (b : Barrier)
  -- vectors: registers 0 .. 31
  | vldr (bytes : Nat) (t : Nat) (a : Addr)
  | vstr (bytes : Nat) (t : Nat) (a : Addr)
  | vldp (bytes : Nat) (t1 t2 : Nat) (a : Addr)
  | vstp (bytes : Nat) (t1 t2 : Nat) (a : Addr)
  | ld1 (r : Arr) (ts : List Nat) (a : Addr)
  | st1 (r : Arr) (ts : List Nat) (a : Addr)
  | ld1r (r : Arr) (t : Nat) (a : Addr)
  | ld1El (esize t i : Nat) (a : Addr)                   -- one element; the others are kept
  | st1El (esize t i : Nat) (a : Addr)
  | v3 (op : V3) (r : Arr) (d n m : Nat)
  | v3el (op : V3) (r : Arr) (d n m i : Nat)            -- mul, mla, mls, fmul, fmla, fmls by element
  | vlong (op : VLong) (upper : Bool) (r : Arr) (d n m : Nat)   -- r: the arrangement of the destination
  | vlongEl (op : VLong) (upper : Bool) (r : Arr) (d n m i : Nat)
  | vshift (op : VShift) (upper : Bool) (r : Arr) (d n : Nat) (k : Nat)   -- r: of the destination
  | vunary (op : VUnary) (upper : Bool) (r : Arr) (d n : Nat)
  | movi (q : Bool) (d : Nat) (lane : W)                 -- every 64-bit lane gets the pattern
  | dupEl (r : Arr) (d n i : Nat)
  | dupGen (r : Arr) (d : Nat) (n : Reg)
  | insEl (esize : Nat) (d di n ni : Nat)
  | insGen (esize : Nat) (d di : Nat) (n : Reg)
  | umov (esize : Nat) (d : Reg) (n ni : Nat)
  | fmovGen (toV : Bool) (d n : Nat)                     -- between x registers and the low 64 bits of v registers
  | fmovW (toV : Bool) (d n : Nat)                       -- between w registers and the low 32 bits of v registers
  | vext (q : Bool) (d n m k : Nat)
  | tbl (tbx q : Bool) (d : Nat) (ts : List Nat) (m : Nat)
  | sha3 (op : Sha3) (d n m a : Nat) (k : Nat)         -- eor3 and bcax use a; xar uses k
  | sha512 (op : Sha512) (d n m : Nat)                  -- d is read too; su0 has no m
  | ldn (r : Arr) (ts : List Nat) (a : Addr)
  | stn (r : Arr) (ts : List Nat) (a : Addr)
  | addhn (r : Arr) (d n m : Nat)
  | across (op : VAcross) (r : Arr) (d n : Nat)
  | aes (inv : Bool) (d n : Nat)                        -- aese, aesd
  | aesmc (inv : Bool) (d n : Nat)                      -- aesmc, aesimc
  | pmull (upper : Bool) (d n m : Nat)                  -- of 64 bits to 128 bits
  | dot (signed q : Bool) (d n m : Nat) (i : Option Nat)  -- sdot, udot of four bytes; by element i of m
  | vimm (orr q : Bool) (d : Nat) (lane : W)            -- orr or bic of every 64-bit lane with the pattern
  -- SVE, for a vector length `vl` (128 or 256 bits, or anyVl) that the file states; z registers 0 .. 31, predicates 0 .. 15
  | ptrue (vl : Nat) (p esize pat : Nat)                  -- pat: 0 for all elements, k for the pattern vlk
  | pfalse (p : Nat)
  | plogic (op : PLogic) (d g n m : Nat)                  -- on bytes, zeroing where g is inactive
  | zload (vl : Nat) (op : ZLoad) (t g : Nat) (a : Addr)  -- ld1d: offset in vectors; ld1rd, ld1rsb: in bytes
  | zldr (vl : Nat) (t : Nat) (a : Addr)                  -- whole register; offset in vectors
  | zstr (vl : Nat) (t : Nat) (a : Addr)
  | pldr (vl : Nat) (p : Nat) (a : Addr)                  -- offset in predicates
  | pstr (vl : Nat) (p : Nat) (a : Addr)
  | z3 (vl : Nat) (op : Z3) (esize d n m : Nat)
  | zp (vl : Nat) (op : ZP) (esize d g n m : Nat)
  | zshift (vl : Nat) (op : ZShift) (esize d n k : Nat)
  | zlogicImm (vl : Nat) (op : Logic) (esize d : Nat) (imm : W)   -- d op= imm, for each element
  | zsel (vl : Nat) (esize d g n m : Nat)
  | zdupEl (vl : Nat) (esize d n i : Nat)
  | zdupImm (vl : Nat) (esize d : Nat) (v : W)
  | zdupGen (vl : Nat) (esize d : Nat) (n : Reg)
  | zmov (vl : Nat) (d n : Nat)                           -- movprfx, and mov of a whole register
  | zadr (vl : Nat) (esize d n m k : Nat)                 -- d = n + (m << k) for each element
  | ztbl (vl : Nat) (tbx : Bool) (esize d n m : Nat)      -- tbl: table n; tbx: d is kept where an index is too large
  | zext (vl : Nat) (d n m k : Nat)                       -- bytes k .. of the pair (n, m)
  | rdvl (vl : Nat) (d : Reg) (k : Int)
  | cntd (vl : Nat) (d : Reg) (esize : Nat) (mul : Nat)
  | zarithImm (vl : Nat) (sub : Bool) (esize d imm : Nat)  -- d + imm or d - imm, for each element
  | zdupQ (vl : Nat) (d n i : Nat)                        -- the 128 bits number i, to every 128 bits
  | zfmaEl (vl : Nat) (sub : Bool) (d n m i : Nat)        -- fmla, fmls by element i of each 128 bits of m
  | zcadd (vl : Nat) (r270 : Bool) (esize d m : Nat)      -- pairs as complex numbers: d + i m, or d - i m
  | zcmpImm (vl : Nat) (ne : Bool) (esize d g n : Nat) (imm : W)   -- cmpeq, cmpne: a predicate, and the flags
  | zsplice (vl : Nat) (esize d g m : Nat)                -- the active range of d, then the first elements of m
  | ptrn (vl : Nat) (two : Bool) (esize d n m : Nat)      -- trn1, trn2 of predicates
  deriving DecidableEq, Repr, Inhabited

end Isa.A64
