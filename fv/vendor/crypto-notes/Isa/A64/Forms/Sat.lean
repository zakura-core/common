import Isa.A64.Forms.Base
/-! # Vectors: doubled products that saturate, dot products -/
namespace Isa.A64.Decode.Form

def mulhV (Rd Rn Rm : BitVec 5) (size : BitVec 2) (U Q : BitVec 1) : Reading :=
  ⟨size == 1#2 || size == 2#2,
   .v3 (if U == 1#1 then .sqrdmulh else .sqdmulh) ⟨sizeBits size, qBits Q / sizeBits size⟩ Rd.toNat Rn.toNat Rm.toNat, none⟩
def mulhEl (Rd Rn : BitVec 5) (H op : BitVec 1) (Rm : BitVec 4) (M L : BitVec 1) (size : BitVec 2) (Q : BitVec 1) : Reading :=
  ⟨size == 1#2 || size == 2#2,
   .v3el (if op == 1#1 then .sqrdmulh else .sqdmulh) ⟨sizeBits size, qBits Q / sizeBits size⟩ Rd.toNat Rn.toNat (eltReg Rm M size).toNat (eltIndex H M L size), none⟩
def dotV (Rd Rn Rm : BitVec 5) (size : BitVec 2) (U Q : BitVec 1) : Reading :=
  ⟨size == 2#2,
   .dot (U == 0#1) (Q == 1#1) Rd.toNat Rn.toNat Rm.toNat none, none⟩
def dotEl (Rd Rn : BitVec 5) (H : BitVec 1) (Rm : BitVec 4) (M L : BitVec 1) (size : BitVec 2) (U Q : BitVec 1) : Reading :=
  ⟨size == 2#2,
   .dot (U == 0#1) (Q == 1#1) Rd.toNat Rn.toNat (M ++ Rm).toNat (some (H ++ L).toNat), none⟩

end Isa.A64.Decode.Form
