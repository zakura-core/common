import Isa.A64.Forms.Base
/-! # Vectors: comparisons, products, shifts that insert, copies of an element -/
namespace Isa.A64.Decode.Form

def cmp (Rd Rn : BitVec 5) (eq : BitVec 1) (Rm : BitVec 5) (size : BitVec 2) (U Q : BitVec 1) : Reading :=
  ⟨size != 3#2 || Q == 1#1,
   .v3 (if U == 1#1 then (if eq == 1#1 then .cmhs else .cmhi) else (if eq == 1#1 then .cmge else .cmgt)) ⟨sizeBits size, qBits Q / sizeBits size⟩ Rd.toNat Rn.toNat Rm.toNat, none⟩
def cmeq0 (Rd Rn : BitVec 5) (op : BitVec 1) (size : BitVec 2) (U Q : BitVec 1) : Reading :=
  ⟨(size != 3#2 || Q == 1#1) && op == 1#1 && U == 0#1,
   .vunary .cmeq0 false ⟨sizeBits size, qBits Q / sizeBits size⟩ Rd.toNat Rn.toNat, none⟩
def umax (Rd Rn : BitVec 5) (o1 : BitVec 1) (Rm : BitVec 5) (size : BitVec 2) (U Q : BitVec 1) : Reading :=
  ⟨size != 3#2 && U == 1#1,
   .v3 (if o1 == 1#1 then .umin else .umax) ⟨sizeBits size, qBits Q / sizeBits size⟩ Rd.toNat Rn.toNat Rm.toNat, none⟩
def vAbs (Rd Rn : BitVec 5) (size : BitVec 2) (U Q : BitVec 1) : Reading :=
  ⟨U == 0#1 && (size != 3#2 || Q == 1#1),
   .vunary .abs false ⟨sizeBits size, qBits Q / sizeBits size⟩ Rd.toNat Rn.toNat, none⟩
def vCnt (Rd Rn : BitVec 5) (size : BitVec 2) (Q : BitVec 1) : Reading :=
  ⟨size == 0#2,
   .vunary .cnt false ⟨8, qBits Q / 8⟩ Rd.toNat Rn.toNat, none⟩
def vNot (Rd Rn : BitVec 5) (Q : BitVec 1) : Reading :=
  ⟨true,
   .vunary .not false ⟨8, qBits Q / 8⟩ Rd.toNat Rn.toNat, none⟩
def vMul (Rd Rn Rm : BitVec 5) (size : BitVec 2) (U Q : BitVec 1) : Reading :=
  ⟨size != 3#2 && U == 0#1,
   .v3 .mul ⟨sizeBits size, qBits Q / sizeBits size⟩ Rd.toNat Rn.toNat Rm.toNat, none⟩
def vMla (Rd Rn Rm : BitVec 5) (size : BitVec 2) (U Q : BitVec 1) : Reading :=
  ⟨size != 3#2,
   .v3 (if U == 1#1 then .mls else .mla) ⟨sizeBits size, qBits Q / sizeBits size⟩ Rd.toNat Rn.toNat Rm.toNat, none⟩
def dupEl (Rd Rn imm5 : BitVec 5) (Q : BitVec 1) : Reading :=
  ⟨imm5.extractLsb' 0 4 != 0#4 && (vdLog imm5 != 3 || Q == 1#1),
   .dupEl ⟨vdEl imm5, qBits Q / vdEl imm5⟩ Rd.toNat Rn.toNat (vdIdx imm5), none⟩
def dupScalar (Rd Rn imm5 : BitVec 5) : Reading :=
  ⟨imm5.extractLsb' 0 4 == 8#4,
   .dupEl ⟨64, 1⟩ Rd.toNat Rn.toNat (vdIdx imm5), none⟩
def sli (Rd Rn : BitVec 5) (immb : BitVec 3) (immh : BitVec 4) (Q : BitVec 1) : Reading :=
  ⟨immh != 0#4 && (Q == 1#1 || !immh.getLsbD 3),
   .vshift .sli false ⟨immhSize immh, qBits Q / immhSize immh⟩ Rd.toNat Rn.toNat ((immh ++ immb).toNat - immhSize immh), none⟩
def sri (Rd Rn : BitVec 5) (immb : BitVec 3) (immh : BitVec 4) (Q : BitVec 1) : Reading :=
  ⟨immh != 0#4 && (Q == 1#1 || !immh.getLsbD 3),
   .vshift .sri false ⟨immhSize immh, qBits Q / immhSize immh⟩ Rd.toNat Rn.toNat (2 * immhSize immh - (immh ++ immb).toNat), none⟩
def shlScalar (Rd Rn : BitVec 5) (immb : BitVec 3) (immh : BitVec 4) : Reading :=
  ⟨immh.getLsbD 3,
   .vshift .shl false ⟨64, 1⟩ Rd.toNat Rn.toNat ((immh ++ immb).toNat - 64), none⟩
def rightScalar (Rd Rn : BitVec 5) (o0 o1 : BitVec 1) (immb : BitVec 3) (immh : BitVec 4) (U : BitVec 1) : Reading :=
  ⟨o1 == 0#1 && immh.getLsbD 3,
   .vshift (rightOp (o0 == 1#1) (U == 1#1)) false ⟨64, 1⟩ Rd.toNat Rn.toNat (128 - (immh ++ immb).toNat), none⟩

end Isa.A64.Decode.Form
