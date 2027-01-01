import Isa.A64.Forms.Base
/-! # SVE, read for vectors of 128 bits -/
namespace Isa.A64.Decode.Form

def zAddP (size : BitVec 2) (Pg : BitVec 3) (Zm Zdn : BitVec 5) : Reading := ⟨size == 3#2, .zp 128 .add 64 Zdn.toNat Pg.toNat Zm.toNat Zm.toNat, none⟩
def zSubP (size : BitVec 2) (Pg : BitVec 3) (Zm Zdn : BitVec 5) : Reading := ⟨size == 3#2, .zp 128 .sub 64 Zdn.toNat Pg.toNat Zm.toNat Zm.toNat, none⟩
def zNegP (size : BitVec 2) (Pg : BitVec 3) (Zn Zd : BitVec 5) : Reading := ⟨size == 3#2, .zp 128 .neg 64 Zd.toNat Pg.toNat Zn.toNat Zn.toNat, none⟩
def zSmulh (size : BitVec 2) (Zm : BitVec 5) (_U : BitVec 1) (Zn Zd : BitVec 5) : Reading := ⟨size == 3#2, .z3 128 .smulh 64 Zd.toNat Zn.toNat Zm.toNat, none⟩
def zCadd (size : BitVec 2) (rot : BitVec 1) (Zm Zdn : BitVec 5) : Reading := ⟨size == 3#2, .zcadd 128 (rot == 1#1) 64 Zdn.toNat Zm.toNat, none⟩
def zAdd (size : BitVec 2) (Zm Zn Zd : BitVec 5) : Reading := ⟨size == 3#2, .z3 128 .add 64 Zd.toNat Zn.toNat Zm.toNat, none⟩
def zSub (size : BitVec 2) (Zm Zn Zd : BitVec 5) : Reading := ⟨size == 3#2, .z3 128 .sub 64 Zd.toNat Zn.toNat Zm.toNat, none⟩
def zAndImm (imm13 : BitVec 13) (Zdn : BitVec 5) : Reading :=
  ⟨maskOk (imm13.extractLsb' 12 1) (imm13.extractLsb' 0 6),
   .zlogicImm 128 .and 64 Zdn.toNat (bitmask (imm13.extractLsb' 12 1) (imm13.extractLsb' 0 6) (imm13.extractLsb' 6 6) 1#1), none⟩
def zOrr (Zm Zn Zd : BitVec 5) : Reading := ⟨true, if Zn == Zm then .zmov 128 Zd.toNat Zn.toNat else .z3 128 .orr 64 Zd.toNat Zn.toNat Zm.toNat, none⟩
def zMovprfx (Zn Zd : BitVec 5) : Reading := ⟨true, .zmov 128 Zd.toNat Zn.toNat, none⟩
/-- One of the two low doublewords to every element -/
def zDup (imm2 : BitVec 2) (tsz Zn Zd : BitVec 5) : Reading :=
  ⟨imm2 == 0#2 && (tsz == 8#5 || tsz == 24#5), .zdupEl 128 64 Zd.toNat Zn.toNat (tsz.toNat / 16), none⟩
def zSel (size : BitVec 2) (Zm : BitVec 5) (Pv : BitVec 4) (Zn Zd : BitVec 5) : Reading := ⟨size == 3#2, .zsel 128 64 Zd.toNat Pv.toNat Zn.toNat Zm.toNat, none⟩
def zLsl (tszh tszl : BitVec 2) (imm3 : BitVec 3) (Zn Zd : BitVec 5) : Reading :=
  ⟨tszh.getLsbD 1, .zshift 128 .lsl 64 Zd.toNat Zn.toNat ((tszh ++ tszl ++ imm3).toNat - 64), none⟩
def zSsra (tszh tszl : BitVec 2) (imm3 : BitVec 3) (_R _U : BitVec 1) (Zn Zda : BitVec 5) : Reading :=
  ⟨tszh.getLsbD 1, .zshift 128 .ssra 64 Zda.toNat Zn.toNat (128 - (tszh ++ tszl ++ imm3).toNat), none⟩
def zTrn1 (size : BitVec 2) (Zm : BitVec 5) (_H : BitVec 1) (Zn Zd : BitVec 5) : Reading :=
  ⟨size == 2#2 || size == 3#2, .z3 128 .trn1 (sizeBits size) Zd.toNat Zn.toNat Zm.toNat, none⟩
def zTrn2 (size : BitVec 2) (Zm : BitVec 5) (_H : BitVec 1) (Zn Zd : BitVec 5) : Reading :=
  ⟨size == 2#2 || size == 3#2, .z3 128 .trn2 (sizeBits size) Zd.toNat Zn.toNat Zm.toNat, none⟩
def pFalse (_S : BitVec 1) (Pd : BitVec 4) : Reading := ⟨true, .pfalse Pd.toNat, none⟩
def pBic (_S : BitVec 1) (Pm Pg Pn Pd : BitVec 4) : Reading := ⟨true, .plogic .bic Pd.toNat Pg.toNat Pn.toNat Pm.toNat, none⟩

/-! These depend on the length of the vectors. -/
def zTbl (size : BitVec 2) (Zm Zn Zd : BitVec 5) : Reading := ⟨size == 0#2, .ztbl 128 false 8 Zd.toNat Zn.toNat Zm.toNat, none⟩
def zTbx (size : BitVec 2) (Zm Zn Zd : BitVec 5) : Reading := ⟨size == 0#2, .ztbl 128 true 8 Zd.toNat Zn.toNat Zm.toNat, none⟩
def rdvl (imm6 : BitVec 6) (Rd : BitVec 5) : Reading := ⟨true, .rdvl 128 Rd.toNat imm6.toInt, none⟩

end Isa.A64.Decode.Form
