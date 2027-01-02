import Isa.A64.Forms.Base
/-! # Division, operations on the bits of one register, prefetch, structures in memory, FPSR -/
namespace Isa.A64.Decode.Form

def udiv (Rd Rn : BitVec 5) (o1 : BitVec 1) (Rm : BitVec 5) (sf : BitVec 1) : Reading :=
  ⟨o1 == 0#1, .udiv (sf == 1#1) Rd.toNat Rn.toNat Rm.toNat, none⟩
def clz (Rd Rn : BitVec 5) (op sf : BitVec 1) : Reading := ⟨op == 0#1, .unary .clz (sf == 1#1) Rd.toNat Rn.toNat, none⟩
def rbit (Rd Rn : BitVec 5) (sf : BitVec 1) : Reading := ⟨true, .unary .rbit (sf == 1#1) Rd.toNat Rn.toNat, none⟩
def rev (Rd Rn : BitVec 5) (opc : BitVec 2) (sf : BitVec 1) : Reading :=
  ⟨if sf == 1#1 then opc == 3#2 else opc == 2#2, .unary .rev (sf == 1#1) Rd.toNat Rn.toNat, none⟩
def prfm (_Rt Rn : BitVec 5) (imm : BitVec 12) (opc size : BitVec 2) : Reading :=
  ⟨opc == 2#2 && size == 3#2, .prfm (mode false false Rn (imm.setWidth 64 <<< 3)), none⟩
def vstReg (Rt Rn : BitVec 5) (S : BitVec 1) (x : BitVec 3) (Rm : BitVec 5) (opc size : BitVec 2) : Reading :=
  ⟨x.getLsbD 1 && (opc == 2#2 && size == 0#2 || opc == 0#2 && (size == 2#2 || size == 3#2)),
   .vstr (2 ^ vScale opc size) Rt.toNat (.idx (orSp Rn) Rm.toNat (mrExt x) (if S = 1#1 then vScale opc size else 0)), none⟩
/-- ld2, ld3, st2 of 128-bit registers (st2 of elements of 32 and 64 bits), with the base register moved on by the number of bytes -/
def structPost (Rt Rn : BitVec 5) (size : BitVec 2) (opcode : BitVec 4) (Rm : BitVec 5) (L Q : BitVec 1) : Reading :=
  let k := if opcode == 8#4 then 2 else 3
  let a := mode true true Rn (BitVec.ofNat 64 (k * qBits Q / 8))
  ⟨Rm == 31#5 && Q == 1#1 && (opcode == 8#4 && (L == 1#1 || size == 2#2 || size == 3#2) || opcode == 4#4 && L == 1#1),
   (if L == 1#1 then Ins.ldn else .stn) ⟨sizeBits size, qBits Q / sizeBits size⟩ (regList Rt.toNat k) a, none⟩
def msrFpsr (Rt : BitVec 5) (op2 : BitVec 3) (CRm CRn : BitVec 4) (op1 : BitVec 3) (o0 L : BitVec 1) : Reading :=
  ⟨Rt == 31#5 && op2 == 1#3 && CRm == 4#4 && CRn == 4#4 && op1 == 3#3 && o0 == 1#1 && L == 0#1, .msr .fpsr 31, none⟩

end Isa.A64.Decode.Form
