import Isa.Instr
/-!
# The fields of an x86-64 encoding

Prefixes, ModRM with SIB and displacement, immediates, and the three kinds of rows (legacy, VEX, EVEX) of the decoder's tables.
Places are counted in bytes from the start of the instruction.
-/
namespace Isa.X86.Dec
open Core

abbrev Bytes := List (BitVec 8)

/-- n bytes from the place k on, little endian -/
def imm (bs : Bytes) (k : Nat) : (n : Nat) → BitVec (8 * n)
  | 0 => 0#0
  | n + 1 => (bs.getD (k + n) 0 ++ imm bs k n).cast (by omega)
/-- a register number from an extension bit and a field of three bits -/
def reg4 (h : BitVec 1) (l : BitVec 3) : Nat := (h ++ l).toNat
/-- the fields reg and r/m of the ModRM byte at k -/
def regF (bs : Bytes) (k : Nat) : BitVec 3 := (bs.getD k 0#8).extractLsb' 3 3
def rmF (bs : Bytes) (k : Nat) : BitVec 3 := (bs.getD k 0#8).extractLsb' 0 3

/-! ## ModRM -/

def dispLen (md : BitVec 2) (noBase : Bool) : Nat := if md = 1#2 then 1 else if md = 2#2 ∨ noBase then 4 else 0
/-- a displacement of n bytes at k; one of a single byte counts in units of N -/
def disp (bs : Bytes) (k n N : Nat) : W :=
  if n = 1 then (bs.getD k 0#8).signExtend 64 * BitVec.ofNat 64 N else if n = 4 then (imm bs k 4).signExtend 64 else 0#64
/-- The operand that ModRM names: the register n or the memory m; fin is the place behind its bytes. -/
structure Rm where
  isReg : Bool
  n : Nat
  m : MemOp
  fin : Nat
def rmo (x b : BitVec 1) (bs : Bytes) (k N : Nat) : Rm :=
  let md := (bs.getD k 0#8).extractLsb' 6 2; let rm := (bs.getD k 0#8).extractLsb' 0 3
  if md = 3#2 then ⟨true, reg4 b rm, {}, k + 1⟩
  else if md = 0#2 ∧ rm = 5#3 then ⟨false, 0, { rel := true, disp := (imm bs (k + 1) 4).signExtend 64 }, k + 5⟩
  else if rm = 4#3 then
    let sib := bs.getD (k + 1) 0#8
    let noBase := sib.extractLsb' 0 3 = 5#3 ∧ md = 0#2
    ⟨false, 0, { base := if noBase then none else some (reg4 b (sib.extractLsb' 0 3)), disp := disp bs (k + 2) (dispLen md noBase) N,
                 index := if sib.extractLsb' 3 3 = 4#3 ∧ x = 0#1 then none else some (reg4 x (sib.extractLsb' 3 3), 2 ^ (sib.extractLsb' 6 2).toNat) },
     k + (2 + dispLen md noBase)⟩
  else ⟨false, 0, { base := some (reg4 b rm), disp := disp bs (k + 1) (dispLen md false) N }, k + (1 + dispLen md false)⟩
/-- as a general register of w bits or memory of that size -/
def Rm.op (r : Rm) (w : Nat) : Operand := if r.isReg then .r r.n w else .mem { r.m with size := w / 8 }
/-- the same in a vector instruction, whose mnemonic gives the size -/
def Rm.op0 (r : Rm) (w : Nat) : Operand := if r.isReg then .r r.n w else .mem r.m
/-- as a vector register of n bits or memory -/
def Rm.vop (r : Rm) (n : Nat) : Operand := if r.isReg then .v r.n n else .mem r.m

def sI (m : SMn) (ops : List Operand) : Instr := { mn := .s m, ops }
def vI (m : VMn) (ops : List Operand) (mask := 0) (zero := false) : Instr := { mn := .v m, ops, mask, zero }

/-! ## Legacy encodings: at most one of the prefixes 66, F2, F3, then REX or not -/

/-- not a prefix -/
def plainOp (op : BitVec 8) : Prop := let v := op.toNat
  v ≠ 240 ∧ v ≠ 242 ∧ v ≠ 243 ∧ v ≠ 38 ∧ v ≠ 46 ∧ v ≠ 54 ∧ v ≠ 62 ∧ v ≠ 100 ∧ v ≠ 101 ∧ v ≠ 102 ∧ v ≠ 103 ∧ (v < 64 ∨ 79 < v)
instance {op} : Decidable (plainOp op) := by unfold plainOp; infer_instance
/-- op is the first byte of the opcode, k the place behind it -/
structure Hd where
  (o66 f2 f3 rex w : Bool)
  (r x b : BitVec 1)
  op : BitVec 8
  k : Nat
def hdRex (o66 f2 f3 : Bool) (bs : Bytes) (k : Nat) : Option Hd :=
  let c := bs.getD k 0#8
  if 64 ≤ c.toNat ∧ c.toNat ≤ 79 then
    if plainOp (bs.getD (k + 1) 0#8) ∧ k + 2 ≤ bs.length then
      some ⟨o66, f2, f3, true, c.extractLsb' 3 1 == 1#1, c.extractLsb' 2 1, c.extractLsb' 1 1, c.extractLsb' 0 1, bs.getD (k + 1) 0#8, k + 2⟩ else none
  else if plainOp c ∧ k + 1 ≤ bs.length then some ⟨o66, f2, f3, false, false, 0#1, 0#1, 0#1, c, k + 1⟩ else none
def hd (bs : Bytes) : Option Hd :=
  let c := bs.getD 0 0#8
  if c = 0x66#8 then hdRex true false false bs 1 else if c = 0xf2#8 then hdRex false true false bs 1
  else if c = 0xf3#8 then hdRex false false true bs 1 else hdRex false false false bs 0
def Hd.rm (h : Hd) (bs : Bytes) (k : Nat) : Rm := rmo h.x h.b bs k 1
def Hd.plain (h : Hd) : Bool := !h.o66 && !h.f2 && !h.f3
/-- the size of the operands in bits -/
def Hd.os (h : Hd) : Nat := if h.w then 64 else 32
/-- without REX the numbers 4 to 7 name ah, ch, dh, bh -/
def reg8 (rex : Bool) (n : Nat) : Nat := if !rex ∧ 4 ≤ n ∧ n ≤ 7 then n + 12 else n
def immOf (w : Nat) (v : W) : Operand := .imm (if w = 64 then v else W.ext v 0 w)
def immOs (w : Bool) (v : BitVec 32) : W := if w then v.signExtend 64 else v.setWidth 64
def relOf (bs : Bytes) (k : Nat) (short : Bool) : W := if short then (bs.getD k 0#8).signExtend 64 else (imm bs k 4).signExtend 64
def alu (n : Nat) : SMn := [SMn.add, .or, .adc, .sbb, .and, .sub, .xor, .cmp].getD n .cmp
def shMn (d : BitVec 3) : SMn := if d = 4#3 then .shl else if d = 5#3 then .shr else .sar
/-- the conditions; those on the parity flag (10, 11) are left out -/
def ccOf (n : Nat) : CC := [CC.o, .no, .b, .ae, .e, .ne, .be, .a, .s, .ns, .o, .o, .l, .ge, .le, .g].getD n .o
def ccOk (n : Nat) : Bool := n != 10 && n != 11

structure HRow where
  is : Bytes → Hd → Bool
  len : Bytes → Hd → Nat
  ins : Bytes → Hd → Instr

/-! ## VEX -/

/-- k is the place behind the opcode -/
structure VH where
  (r x b : BitVec 1)
  (w l : Bool)
  v : Nat
  pp : BitVec 2
  map : Nat
  op : BitVec 8
  k : Nat
def vhd (bs : Bytes) : Option VH :=
  let b1 := bs.getD 1 0#8; let b2 := bs.getD 2 0#8
  if bs.getD 0 0#8 = 0xc5#8 ∧ 3 ≤ bs.length then
    some ⟨~~~b1.extractLsb' 7 1, 0#1, 0#1, false, b1.extractLsb' 2 1 == 1#1, 15 - (b1.extractLsb' 3 4).toNat, b1.extractLsb' 0 2, 1, b2, 3⟩
  else if bs.getD 0 0#8 = 0xc4#8 ∧ 4 ≤ bs.length then
    some ⟨~~~b1.extractLsb' 7 1, ~~~b1.extractLsb' 6 1, ~~~b1.extractLsb' 5 1, b2.extractLsb' 7 1 == 1#1, b2.extractLsb' 2 1 == 1#1,
      15 - (b2.extractLsb' 3 4).toNat, b2.extractLsb' 0 2, (b1.extractLsb' 0 5).toNat, bs.getD 3 0#8, 4⟩
  else none
def VH.rm (h : VH) (bs : Bytes) : Rm := rmo h.x h.b bs h.k 1
def VH.vl (h : VH) : Nat := if h.l then 256 else 128
def VH.os (h : VH) : Nat := if h.w then 64 else 32
def xMn (pp : BitVec 2) : SMn := if pp = 1#2 then .shlx else if pp = 2#2 then .sarx else .shrx
/-- reg, vvvv, r/m -/
def vexOps (bs : Bytes) (h : VH) : List Operand := [.v (reg4 h.r (regF bs h.k)) h.vl, .v h.v h.vl, (h.rm bs).vop h.vl]
/-- vvvv, r/m, a byte -/
def vexShOps (bs : Bytes) (h : VH) : List Operand :=
  [.v h.v h.vl, .v (reg4 h.b ((bs.getD h.k 0#8).extractLsb' 0 3)) h.vl, .imm ((bs.getD (h.k + 1) 0#8).setWidth 64)]

/-- map: 1, 2, 3 for 0F, 0F38, 0F3A; pp: 0 to 3 for none, 66, F3, F2.  A field that is none may have either value. -/
structure VRow where
  map : Nat
  pp : BitVec 2
  op : BitVec 8
  w : Option Bool := none
  l : Option Bool := none
  reg : Option Bool := none           -- r/m names a register
  digit : Option (BitVec 3) := none   -- the field reg is a part of the opcode
  v : Bool := true                    -- vvvv names a register
  k : Bool := false                   -- reg and vvvv name mask registers
  modrm : Bool := true
  imm : Nat := 0                      -- bytes behind ModRM
  ins : Bytes → VH → Instr
def VRow.is (r : VRow) (bs : Bytes) (h : VH) : Bool :=
  h.op == r.op && h.map == r.map && h.pp == r.pp && r.w.all (h.w == ·) && r.l.all (h.l == ·) && r.reg.all ((h.rm bs).isReg == ·) &&
  r.digit.all (regF bs h.k == ·) && (r.v || h.v == 0) && (!r.k || h.r == 0#1 && h.v < 8)
def VRow.len (r : VRow) (bs : Bytes) (h : VH) : Nat := if r.modrm then (h.rm bs).fin + r.imm else h.k

/-! ## EVEX: the opcode is byte 4, ModRM byte 5 -/

structure EH where
  (r x b rr z : BitVec 1)
  (w bc : Bool)
  (v ll aaa map : Nat)
  pp : BitVec 2
  op : BitVec 8
def ehd (bs : Bytes) : Option EH :=
  let p0 := bs.getD 1 0#8; let p1 := bs.getD 2 0#8; let p2 := bs.getD 3 0#8
  if bs.getD 0 0#8 = 0x62#8 ∧ 6 ≤ bs.length ∧ p0.extractLsb' 3 1 = 0#1 ∧ p1.extractLsb' 2 1 = 1#1 then
    some ⟨~~~p0.extractLsb' 7 1, ~~~p0.extractLsb' 6 1, ~~~p0.extractLsb' 5 1, ~~~p0.extractLsb' 4 1, p2.extractLsb' 7 1, p1.extractLsb' 7 1 == 1#1,
      p2.extractLsb' 4 1 == 1#1, (~~~(p2.extractLsb' 3 1 ++ p1.extractLsb' 3 4)).toNat, (p2.extractLsb' 5 2).toNat, (p2.extractLsb' 0 3).toNat,
      (p0.extractLsb' 0 3).toNat, p1.extractLsb' 0 2, bs.getD 4 0#8⟩
  else none
def EH.rm (h : EH) (bs : Bytes) (N : Nat) : Rm := rmo h.x h.b bs 5 N
def EH.vl (h : EH) : Nat := 128 * 2 ^ h.ll
def EH.reg (h : EH) (bs : Bytes) : Nat := h.rr.toNat * 16 + reg4 h.r (regF bs 5)
def EH.op2 (h : EH) (r : Rm) (n : Nat) : Operand := if r.isReg then .v (h.x.toNat * 16 + r.n) n else .mem { r.m with bcast := h.bc }
/-- the unit of a displacement of one byte, for a whole vector or a broadcast element -/
def EH.full (h : EH) : Nat := if h.bc then (if h.w then 8 else 4) else 16 * 2 ^ h.ll
def evexOps (bs : Bytes) (h : EH) : List Operand := [.v (h.reg bs) h.vl, .v h.v h.vl, h.op2 (h.rm bs h.full) h.vl]
def evexShOps (bs : Bytes) (h : EH) : List Operand :=
  [.v h.v h.vl, h.op2 (h.rm bs h.full) h.vl, .imm ((bs.getD (h.rm bs h.full).fin 0#8).setWidth 64)]

/-- no mask; a mask; a mask and zeroing; zeroing only if r/m is a register -/
inductive Masking | none | merge | zero | zeroReg
  deriving DecidableEq
structure ERow where
  map : Nat
  pp : BitVec 2
  op : BitVec 8
  w : Option Bool := none
  ll : List Nat := [0, 1, 2]          -- 128, 256, 512 bits
  reg : Option Bool := none
  digit : Option (BitVec 3) := none
  v : Bool := true
  mask : Masking := .zero
  bc : Bool := false                  -- a broadcast from memory is allowed
  k : Bool := false                   -- reg names a mask register
  g : Bool := false                   -- reg names a general register
  unit : EH → Nat := EH.full
  imm : Nat := 0
  also : Bytes → EH → Bool := fun _ _ => true
  ins : Bytes → EH → Instr
def ERow.is (r : ERow) (bs : Bytes) (h : EH) : Bool :=
  let reg := (h.rm bs (r.unit h)).isReg
  h.op == r.op && h.map == r.map && h.pp == r.pp && r.w.all (h.w == ·) && r.ll.contains h.ll && r.reg.all (reg == ·) && r.digit.all (regF bs 5 == ·) &&
  (r.v || h.v == 0) && (h.aaa == 0 || r.mask != .none) && (h.z == 0#1 || h.aaa != 0 && (r.mask == .zero || r.mask == .zeroReg && reg)) &&
  (!h.bc || r.bc && !reg) && (!r.k || h.r == 0#1 && h.rr == 0#1) && (!r.g || h.rr == 0#1) && r.also bs h
def ERow.len (r : ERow) (bs : Bytes) (h : EH) : Nat := (h.rm bs (r.unit h)).fin + r.imm

end Isa.X86.Dec
