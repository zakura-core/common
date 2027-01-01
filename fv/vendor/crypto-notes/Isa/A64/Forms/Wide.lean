import Isa.A64.Forms.Base
/-! # Vectors: widening, narrowing and pairwise sums, sums across a vector -/
namespace Isa.A64.Decode.Form

def addWide (Rd Rn : BitVec 5) (o1 : BitVec 1) (Rm : BitVec 5) (size : BitVec 2) (U Q : BitVec 1) : Reading :=
  ⟨size != 3#2,
   .vlong (if o1 == 1#1 then (if U == 1#1 then .usubw else .ssubw) else (if U == 1#1 then .uaddw else .saddw)) (Q == 1#1) ⟨2 * sizeBits size, 64 / sizeBits size⟩ Rd.toNat Rn.toNat Rm.toNat, none⟩
def addLong (Rd Rn : BitVec 5) (o1 : BitVec 1) (Rm : BitVec 5) (size : BitVec 2) (U Q : BitVec 1) : Reading :=
  ⟨size != 3#2,
   .vlong (if o1 == 1#1 then (if U == 1#1 then .usubl else .ssubl) else (if U == 1#1 then .uaddl else .saddl)) (Q == 1#1) ⟨2 * sizeBits size, 64 / sizeBits size⟩ Rd.toNat Rn.toNat Rm.toNat, none⟩
def addhn (Rd Rn : BitVec 5) (o1 : BitVec 1) (Rm : BitVec 5) (size : BitVec 2) (U Q : BitVec 1) : Reading :=
  ⟨size != 3#2 && o1 == 0#1 && U == 0#1 && Q == 0#1,
   .addhn ⟨sizeBits size, 64 / sizeBits size⟩ Rd.toNat Rn.toNat Rm.toNat, none⟩
def addp (Rd Rn Rm : BitVec 5) (size : BitVec 2) (Q : BitVec 1) : Reading :=
  ⟨size != 3#2 || Q == 1#1,
   .v3 .addp ⟨sizeBits size, qBits Q / sizeBits size⟩ Rd.toNat Rn.toNat Rm.toNat, none⟩
def uhadd (Rd Rn Rm : BitVec 5) (size : BitVec 2) (U Q : BitVec 1) : Reading :=
  ⟨size != 3#2 && U == 1#1,
   .v3 .uhadd ⟨sizeBits size, qBits Q / sizeBits size⟩ Rd.toNat Rn.toNat Rm.toNat, none⟩
def uaddlv (Rd Rn : BitVec 5) (size : BitVec 2) (U Q : BitVec 1) : Reading :=
  ⟨size != 3#2 && (size != 2#2 || Q == 1#1) && U == 1#1,
   .across .uaddlv ⟨sizeBits size, qBits Q / sizeBits size⟩ Rd.toNat Rn.toNat, none⟩
def umaxv (Rd Rn : BitVec 5) (op : BitVec 1) (size : BitVec 2) (U Q : BitVec 1) : Reading :=
  ⟨size != 3#2 && (size != 2#2 || Q == 1#1) && U == 1#1 && op == 0#1,
   .across .umaxv ⟨sizeBits size, qBits Q / sizeBits size⟩ Rd.toNat Rn.toNat, none⟩

end Isa.A64.Decode.Form
