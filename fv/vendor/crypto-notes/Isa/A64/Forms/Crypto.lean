import Isa.A64.Forms.Base
/-! # The instructions for AES, SHA-3 and products of polynomials -/
namespace Isa.A64.Decode.Form

def aes (Rd Rn : BitVec 5) (D : BitVec 1) : Reading := ⟨true, .aes (D == 1#1) Rd.toNat Rn.toNat, none⟩
def aesmc (Rd Rn : BitVec 5) (D : BitVec 1) : Reading := ⟨true, .aesmc (D == 1#1) Rd.toNat Rn.toNat, none⟩
def eor3 (Rd Rn Ra Rm : BitVec 5) : Reading := ⟨true, .sha3 .eor3 Rd.toNat Rn.toNat Rm.toNat Ra.toNat 0, none⟩
def bcax (Rd Rn Ra Rm : BitVec 5) : Reading := ⟨true, .sha3 .bcax Rd.toNat Rn.toNat Rm.toNat Ra.toNat 0, none⟩
def rax1 (Rd Rn Rm : BitVec 5) : Reading := ⟨true, .sha3 .rax1 Rd.toNat Rn.toNat Rm.toNat 0 0, none⟩
def xar (Rd Rn : BitVec 5) (imm6 : BitVec 6) (Rm : BitVec 5) : Reading := ⟨true, .sha3 .xar Rd.toNat Rn.toNat Rm.toNat 0 imm6.toNat, none⟩
def pmull (Rd Rn Rm : BitVec 5) (size : BitVec 2) (Q : BitVec 1) : Reading := ⟨size == 3#2, .pmull (Q == 1#1) Rd.toNat Rn.toNat Rm.toNat, none⟩

end Isa.A64.Decode.Form
